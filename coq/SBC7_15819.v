(* SBC7_15819.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15819) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15819_00 : ~halts (TM_from_str "1RB1LD_1RC0RG_1LA1LE_0LF0LA_1RB0RD_0LC---_0RG1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LG_1RA1RE_0RF0RA_1LB0LD_0RC---_0LG1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C D A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15819_01 : ~halts (TM_from_str "1RB1LD_1RC0RG_1LA1LE_0RF0LA_0LG0RD_0LC0LF_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LG_1RA1RE_0LF0RA_0RG0LD_0RC0RF_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15819_02 : ~halts (TM_from_str "1RB1LD_1RC0RG_1LA1LE_1LF0LA_0LD0RD_0LC---_0RB1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LG_1RA1RE_1RF0RA_0RD0LD_0RC---_0LB1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C D A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15819_03 : ~halts (TM_from_str "1RB1LD_1RC0RG_1LA1LE_1LF0LA_0RB0RD_0LC---_0RC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LG_1RA1RE_1RF0RA_0LB0LD_0RC---_0LC1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C D A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15819_04 : ~halts (TM_from_str "1RB1LD_1RC0RG_1LA1LE_1LF0LA_1RB0RD_0LC---_0RB1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LG_1RA1RE_1RF0RA_1LB0LD_0RC---_0LB1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C D A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15819_05 : ~halts (TM_from_str "1RB1LD_1RC0RG_1LA1RC_0LE0LA_0LF---_0LC0RE_0RG1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LG_1RA1LC_0RE0RA_0RF---_0RC0LE_0LG1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C D A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_15819_06 : ~halts (TM_from_str "1RB1LD_1RC0RG_1LA1RF_0LC1LE_0RF---_0RB0RA_1RC1LD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A G A [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15819_07 : ~halts (TM_from_str "1RB1LD_1RC0RG_1LD0RA_0LE0RE_1LB0RF_1RG---_0RC0LG") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat B A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15819_08 : ~halts (TM_from_str "1RB1LD_1RC0RG_1LD0RF_1RE0LD_0LA0RB_0RE0LC_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C E [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15819_09 : ~halts (TM_from_str "1RB1LD_1RC0RG_1LD0RF_1RE0LD_0LA0RB_0RE0LC_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C E [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15819_10 : ~halts (TM_from_str "1RB1LD_1RC0RG_1LD0RF_1RE0LD_0LA0RB_0RE0LC_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C E [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15819_11 : ~halts (TM_from_str "1RB1LD_1RC0RG_1LD0RG_0RF1RE_1LA0RF_0RC0LE_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=00111 d1=11111 d1a=11 *)
Lemma sbc7_15819_12 : ~halts (TM_from_str "1RB1LD_1RC0RG_1LD1RE_0LA1LD_0RC1RF_0LG1RB_---0RC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D E B [1] [1] [1;1;1] [1] [0;0;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=1101 d1a=11 *)
Lemma sbc7_15819_13 : ~halts (TM_from_str "1RB1LD_1RC0RG_1LD1RF_0LA0LE_0LA1LD_0RB0LA_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F G [1] [1] [0;1] [1] [0;0;0;1] [1;1;0;1] [0;1;0;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=1101 d1a=11 *)
Lemma sbc7_15819_14 : ~halts (TM_from_str "1RB1LD_1RC0RG_1LD1RF_0LA0LE_0LE1LD_0RB0LE_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F G [1] [1] [0;1] [1] [0;0;0;1] [1;1;0;1] [0;1;0;1] [1;1] [0;0;1] 15000%N. Qed.
