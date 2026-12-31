(* SBC7_20261.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20261) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20261_00 : ~halts (TM_from_str "1RB1RE_1RC0RD_1LB0RA_0RG1LE_0LF---_1LB0LG_1LB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B G [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20261_01 : ~halts (TM_from_str "1RB1RE_1RC0RD_1LB0RA_1LG1LE_0LF---_1LB0LC_0RG0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20261_02 : ~halts (TM_from_str "1RB1RE_1RC0RD_1LD0RA_0RC1LA_1RC0LF_1LE0LG_1LE---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat E A D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20261_03 : ~halts (TM_from_str "1RB1RE_1RC0RD_1LD1LA_1RC0LE_1LF0RB_1LD0LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC0LD_1RD1RA_1LC0RE_1RF0LB_1RD0RG_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F D [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20261_04 : ~halts (TM_from_str "1RB1RE_1RC0RE_1LD0RA_0LF1LB_0RC0LE_1LB0LG_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20261_05 : ~halts (TM_from_str "1RB1RE_1RC0RE_1LD0RA_0LF1LB_0RC0LE_1LB0LG_1LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20261_06 : ~halts (TM_from_str "1RB1RE_1RC0RE_1LD0RA_0LF1LB_0RC1LD_1LB0LG_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20261_07 : ~halts (TM_from_str "1RB1RE_1RC0RE_1LD0RA_0LG1LB_0RC0LF_0RC---_1LB0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20261_08 : ~halts (TM_from_str "1RB1RE_1RC0RE_1LD0RA_1RD1LB_0RC1LF_0LG---_1LB0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_20261_09 : ~halts (TM_from_str "1RB1RE_1RC0RE_1LD1LF_---0LA_0LC1RB_0LG0RE_1RC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC0LE_1RD1RF_---0RA_0RC1LB_0RG0LE_1LC0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C G C [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=100 d1=111 d1a=111 *)
Lemma sbc7_20261_10 : ~halts (TM_from_str "1RB1RE_1RC0RF_0LD1RA_1LB1LD_0RG1RF_0RA0LB_---1LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [1] [1] [1] [1] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=1101 d1=0101 d1a=1 *)
Lemma sbc7_20261_11 : ~halts (TM_from_str "1RB1RE_1RC0RF_1LD0RA_---0LE_1LD1LF_0LA1RG_1RC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E C B [0] [1] [1;0] [1] [1;1;0;1] [0;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=1101 d1=0101 d1a=1 *)
Lemma sbc7_20261_12 : ~halts (TM_from_str "1RB1RE_1RC0RF_1LD0RA_---0LE_1LD1LF_0LA1RG_1RC0RG") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E C B [0] [1] [1;0] [1] [1;1;0;1] [0;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_20261_13 : ~halts (TM_from_str "1RB1RE_1RC0RF_1LD1RD_0RB0LE_0LG1LD_0LD---_1RA1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_20261_14 : ~halts (TM_from_str "1RB1RE_1RC0RF_1LD1RD_0RB0LE_0LG1LD_1RC---_1RA1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.
