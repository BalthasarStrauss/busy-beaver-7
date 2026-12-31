(* SBC7_20020.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20020) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=0101 d1a=01 *)
Lemma sbc7_20020_00 : ~halts (TM_from_str "1RB1RA_1LC0RF_1RE0LD_1LC1LG_---0RA_1RA0LD_0RC0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [1;1;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=0101 d1a=01 *)
Lemma sbc7_20020_01 : ~halts (TM_from_str "1RB1RA_1LC0RF_1RE0LD_1LC1LG_---0RA_1RA1LG_0RC0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [1;1;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=110101 d1=010101 d1a=01 *)
Lemma sbc7_20020_02 : ~halts (TM_from_str "1RB1RA_1LC0RF_1RE1LD_0LB0LG_0LF0RA_0LE0RB_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B B A [0] [1] [1;1;0] [1] [1;1;0;1;0;1] [0;1;0;1;0;1] [1;1;0;1;1;0] [0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=011 d1=111 d1a=11 *)
Lemma sbc7_20020_03 : ~halts (TM_from_str "1RB1RA_1LC0RG_---1LD_0LE1LE_1LF1LF_0LG0LD_0RA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LG_---1RD_0RE1RE_1RF1RF_0RG0RD_0LA1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E D [1] [1] [1] [1] [0;1;1] [1;1;1] [1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=0101 d1a=- *)
Lemma sbc7_20020_04 : ~halts (TM_from_str "1RB1RA_1LC0RG_0RA0LD_1LE0LF_0RE0LB_1RG---_0RA0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A B [0] [0] [1;0] [0] [0;1;1;0] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1101 d1a=11 *)
Lemma sbc7_20020_05 : ~halts (TM_from_str "1RB1RA_1LC0RG_0RD0LD_1LE1LF_0RF---_1RA0LB_0RA0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [1;0;0;1] [1;1;0;1] [1;0;1;0] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1101 d1a=11 *)
Lemma sbc7_20020_06 : ~halts (TM_from_str "1RB1RA_1LC0RG_0RD0LD_1LE1LF_0RF---_1RA0LB_0RA0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [1;0;0;1] [1;1;0;1] [1;0;1;0] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1101 d1a=11 *)
Lemma sbc7_20020_07 : ~halts (TM_from_str "1RB1RA_1LC0RG_0RD0LD_1LE1LF_0RF---_1RA0LB_0RA1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [1;0;0;1] [1;1;0;1] [1;0;1;0] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_20020_08 : ~halts (TM_from_str "1RB1RA_1LC0RG_1LD0RD_1RA1LE_0LF---_0LB1LC_0RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A G [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_20020_09 : ~halts (TM_from_str "1RB1RA_1LC0RG_1LE0LD_0LB1LC_1RF---_1LC1RA_0RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_20020_10 : ~halts (TM_from_str "1RB1RA_1LC0RG_1LE0LD_0LE1LC_1RF---_0LD1LA_0RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A G [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_20020_11 : ~halts (TM_from_str "1RB1RA_1LC0RG_1LF0LD_0LE1LC_1LC1LA_1RE---_0RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1010 d1a=- *)
Lemma sbc7_20020_12 : ~halts (TM_from_str "1RB1RA_1LC0RG_1LF0LD_1LE0LF_0RE0LB_1RG---_0RA0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G A [1] [0] [0;1] [0] [1;1;0;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_20020_13 : ~halts (TM_from_str "1RB1RA_1LC0RG_1LF0LD_1LE1LC_1RC---_1RA0RC_0RA1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_20020_14 : ~halts (TM_from_str "1RB1RA_1LC0RG_1LF0LD_1LE1LC_1RC0RC_1RA---_0RA1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A G [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.
