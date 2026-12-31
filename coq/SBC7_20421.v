(* SBC7_20421.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20421) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20421_00 : ~halts (TM_from_str "1RB1RG_1RC0RF_1LD0RA_1RC0LE_1LD0LE_0RC---_0LG1RD") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat D A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20421_01 : ~halts (TM_from_str "1RB1RG_1RC0RF_1LD0RA_1RC0LE_1LD0LE_0RC---_1RB1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20421_02 : ~halts (TM_from_str "1RB1RG_1RC0RF_1LD0RA_1RC0LE_1LD0LE_0RC---_1RD1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20421_03 : ~halts (TM_from_str "1RB1RG_1RC0RF_1LD0RA_1RD1LE_1LB0LE_0RC0LG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20421_04 : ~halts (TM_from_str "1RB1RG_1RC0RF_1LD0RA_1RD1LE_1LB0LE_0RC1LD_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20421_05 : ~halts (TM_from_str "1RB1RG_1RC0RF_1LD0RA_1RE0LD_0LF0RA_0RC1LD_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_20421_06 : ~halts (TM_from_str "1RB1RG_1RC0RF_1LD1RG_1RB0LE_1LA1LD_0LA---_0RB0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_20421_07 : ~halts (TM_from_str "1RB1RG_1RC0RF_1LD1RG_1RB0LE_1LA1LD_0LD---_0RB0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20421_08 : ~halts (TM_from_str "1RB1RG_1RC0RF_1RD0LE_0LC0RA_1LC1RE_0RA0RG_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B A [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_20421_09 : ~halts (TM_from_str "1RB1RG_1RC0RF_1RD1LC_0LC0RE_0LF1LD_0RA0LC_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F G [1] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_20421_10 : ~halts (TM_from_str "1RB1RG_1RC0RF_1RD1LC_0LC0RE_1RB1LD_0RA0LC_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F G [1] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_20421_11 : ~halts (TM_from_str "1RB1RG_1RC0RF_1RD1LC_0LC0RE_1RB1LD_0RA0RG_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F G [1] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_20421_12 : ~halts (TM_from_str "1RB1RG_1RC0RG_0LD0RF_0LF0RE_1LC---_1RD1LA_0RB0LG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A G F [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=101011 d1=011011 d1a=- *)
Lemma sbc7_20421_13 : ~halts (TM_from_str "1RB1RG_1RC0RG_0LD1RE_1LG1LE_0RA0LF_0LD1LA_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F C B [0] [1] [1;0;0] [1] [1;0;1;0;1;1] [0;1;1;0;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001111 d1=001101 d1a=- *)
Lemma sbc7_20421_14 : ~halts (TM_from_str "1RB1RG_1RC0RG_0RD---_1LE0RB_1LF0RE_0LG1LE_1LA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC0LG_0LD---_1RE0LB_1RF0LE_0RG1RE_1RA0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B E F [0] [1] [0;1;0] [1] [0;0;1;1;1;1] [0;0;1;1;0;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1;1] 15000%N. Qed.
