(* SBC7_17110.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17110) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17110_00 : ~halts (TM_from_str "1RB1RE_1RC1LE_0RD1LA_0LE0RF_1RF0LC_0RG---_1LA1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17110_01 : ~halts (TM_from_str "1RB1RE_1RC1LE_0RD1LE_1LB1RF_---0LF_0RG1LA_0LB0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17110_02 : ~halts (TM_from_str "1RB1RE_1RC1LE_1LD0RF_1RG1LA_---0RF_0RG0LC_0LC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17110_03 : ~halts (TM_from_str "1RB1RE_1RC1LE_1LD0RF_1RG1LA_---0RF_0RG0LC_1LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17110_04 : ~halts (TM_from_str "1RB1RE_1RC1LE_1LD0RF_1RG1LA_---0RF_0RG0LF_0LC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C G [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17110_05 : ~halts (TM_from_str "1RB1RE_1RC1LE_1LD1LA_1RG1LA_---0RF_0RG0LC_0LC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C G [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17110_06 : ~halts (TM_from_str "1RB1RE_1RC1LE_1LD1LA_1RG1LA_---0RF_0RG0LC_1LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C G [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17110_07 : ~halts (TM_from_str "1RB1RE_1RC1LE_1LD1LA_1RG1LA_---0RF_0RG0LF_0LC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17110_08 : ~halts (TM_from_str "1RB1RE_1RC1LF_0LD0LF_0LA0RE_1LD0LE_---0RG_1RA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_17110_09 : ~halts (TM_from_str "1RB1RE_1RC1LF_1LD1RE_1LB0LD_1LA0RB_0LE0LG_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC1RF_1RD1LE_1RB0RD_1RA0LB_0RE0RG_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C D G [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_17110_10 : ~halts (TM_from_str "1RB1RE_1RC1LG_0LD---_0RA1LD_1RF0RF_0LG1RD_0LB1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A F [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_17110_11 : ~halts (TM_from_str "1RB1RE_1RC1LG_0LD---_0RA1LD_1RF0RF_0LG1RF_0LB1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A F [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17110_12 : ~halts (TM_from_str "1RB1RE_1RC1LG_1RD---_0LE1RE_0RA0RF_0LG0RA_0LB1LG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G E A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=111110 d1=111111 d1a=- *)
Lemma sbc7_17110_13 : ~halts (TM_from_str "1RB1RE_1RC1RA_1LD1RG_---0LE_1RA0LF_1LA1LD_1LC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F A B [0] [0] [0;1;0] [0] [1;1;1;1;1;0] [1;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17110_14 : ~halts (TM_from_str "1RB1RE_1RC1RB_0LD0LF_1LE0RD_1LF---_1LA0RG_0RA0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B C [1] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1;1] 15000%N. Qed.
