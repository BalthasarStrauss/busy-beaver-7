(* SBC7_17082.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17082) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_17082_00 : ~halts (TM_from_str "1RB1RE_1LC0RG_0LG0LD_1LE0LF_1RA---_0LB1LC_0RE0RC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C G E [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_17082_01 : ~halts (TM_from_str "1RB1RE_1LC0RG_0RA0LD_0LB1LD_1RF---_0RG1RC_0RA0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A F [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_17082_02 : ~halts (TM_from_str "1RB1RE_1LC0RG_0RA0LD_0LE---_1LF0LG_1RG0LC_1LB0RC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A C [0] [0] [0;1;1] [0] [0;0;0;0;1;0] [0;1;0;0;1;0] [0;1;1;0;1;1] [0;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17082_03 : ~halts (TM_from_str "1RB1RE_1LC0RG_0RA0LD_1LE0LC_1RF1RC_1LB0RA_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17082_04 : ~halts (TM_from_str "1RB1RE_1LC0RG_0RA1LD_0RA0RD_1RC1LF_0LE0LC_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17082_05 : ~halts (TM_from_str "1RB1RE_1LC0RG_0RA1LD_0RA0RD_1RC1LF_0LE0LD_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17082_06 : ~halts (TM_from_str "1RB1RE_1LC0RG_0RA1LD_1RA0RC_0RD0LF_1LA1LF_---1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F E C [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=010 d1=011 d1a=- *)
Lemma sbc7_17082_07 : ~halts (TM_from_str "1RB1RE_1LC0RG_0RA1LD_1RA1LB_1RD0RF_0LE0RA_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A F [1] [0] [1] [0] [0;1;0] [0;1;1] [1;1;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_17082_08 : ~halts (TM_from_str "1RB1RE_1LC0RG_0RA1RD_1LA0RE_0RF0LE_1LD0RC_---1LC") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat A F A [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_17082_09 : ~halts (TM_from_str "1RB1RE_1LC0RG_0RA1RD_1LA0RE_0RF0LE_1LD0RC_---1RE") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat A F A [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17082_10 : ~halts (TM_from_str "1RB1RE_1LC0RG_1LD0LC_1RA0LC_0LF---_0LD0RA_0RF0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B F [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17082_11 : ~halts (TM_from_str "1RB1RE_1LC0RG_1LD1LB_1RA1RF_---1RD_0RB0LC_1RD1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D B [1] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001111 d1=111111 d1a=111 *)
Lemma sbc7_17082_12 : ~halts (TM_from_str "1RB1RE_1LC0RG_1LE0LD_0LB1LC_1RF---_0LA1RA_0RA0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [1] [1] [0;1] [1] [0;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1;1] [0;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001111 d1=111111 d1a=111 *)
Lemma sbc7_17082_13 : ~halts (TM_from_str "1RB1RE_1LC0RG_1LE0LD_0LB1LC_1RF---_1RF1RA_0RA0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [1] [1] [0;1] [1] [0;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1;1] [0;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_17082_14 : ~halts (TM_from_str "1RB1RE_1LC0RG_1LF0LD_0RE---_0LC0RA_1RG1LE_0LD1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LG_1RF0RD_0LE---_0RC0LA_1LG1RE_0RD1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G C F [0] [0] [1;0] [0] [1;1;0;0] [1;1;0;1] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.
