(* SBC7_14345.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14345) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_14345_00 : ~halts (TM_from_str "1RB0LG_0RC0LE_1RD0LF_1LB0RA_1LC1LG_1LE0RC_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0RE_1LD0RF_1RB0LA_1RC1RG_1RE0LC_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E C [0] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14345_01 : ~halts (TM_from_str "1RB0LG_0RC0LE_1RD0RG_1LB0RE_0LF0LE_1RG1LE_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F A C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_14345_02 : ~halts (TM_from_str "1RB0LG_0RC0LE_1RD1LC_1LB0RB_1LF0RC_1LA0LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0RE_1LD1RC_1RB0LB_1RF0LC_1RA0RG_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B B A [0] [1] [1;0;0] [1] [0;0;1;1;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=101 d1=100 d1a=- *)
Lemma sbc7_14345_03 : ~halts (TM_from_str "1RB0LG_0RC0LE_1RD1LC_1LB1RA_1LF1LG_1LD1LE_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0RE_1LD1RC_1RB1LA_1RF1RG_1RD1RE_---0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C E F [0] [1] [1] [1] [1;0;1] [1;0;0] [1;1;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_14345_04 : ~halts (TM_from_str "1RB0LG_0RC0LE_1RD1LF_1LE0RA_1LF0LE_0LA0LD_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0RE_1LD1RF_1RE0LA_1RF0RE_0RA0RD_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E F [0] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14345_05 : ~halts (TM_from_str "1RB0LG_0RC0LE_1RD1RF_1LB1RF_1LC---_0LG1LA_0LB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0RE_1LD1LF_1RB1LF_1RC---_0RG1RA_0RB0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=1 d0=1001 d1=1000 d1a=- *)
Lemma sbc7_14345_06 : ~halts (TM_from_str "1RB0LG_0RC0LE_1RD1RF_1LE0LA_0LF0LE_0RA1LD_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0RE_1LD1LF_1RE0RA_0RF0RE_0LA1RD_1LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat C E F [0] [1] [1;0] [1] [1;0;0;1] [1;0;0;0] [1;0;1;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=110 d1=010 d1a=- *)
Lemma sbc7_14345_07 : ~halts (TM_from_str "1RB0LG_0RC0LF_0LD0RA_1LE0LB_1LF1LC_0LA0LD_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0RF_0RD0LA_1RE0RB_1RF1RC_0RA0RD_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D C [1] [0] [0] [0] [1;1;0] [0;1;0] [0;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=110 d1=010 d1a=- *)
Lemma sbc7_14345_08 : ~halts (TM_from_str "1RB0LG_0RC0LF_0LD0RA_1LE0LD_1LF1LC_0LA0LD_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0RF_0RD0LA_1RE0RD_1RF1RC_0RA0RD_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D C [1] [0] [0] [0] [1;1;0] [0;1;0] [0;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_14345_09 : ~halts (TM_from_str "1RB0LG_0RC0LF_0LD0RB_1RE0LA_1LC1RA_1RG---_0RE0LG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G B A [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14345_10 : ~halts (TM_from_str "1RB0LG_0RC0LF_0LD0RG_1RE0LE_0RF0LE_1LC1LG_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14345_11 : ~halts (TM_from_str "1RB0LG_0RC0LF_0LD0RG_1RE0LE_0RF1LC_1LC0LG_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14345_12 : ~halts (TM_from_str "1RB0LG_0RC0LF_0RD---_1LE0RE_0LF0LA_1LA1RB_0LB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0RF_0LD---_1RE0LE_0RF0RA_1RA1LB_0RB0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F G [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14345_13 : ~halts (TM_from_str "1RB0LG_0RC0LF_0RD---_1LE0RE_0LF0LA_1LG0LB_0RE1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0RF_0LD---_1RE0LE_0RF0RA_1RG0RB_0LE1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F A [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14345_14 : ~halts (TM_from_str "1RB0LG_0RC0LF_0RD---_1LE0RE_0LF0RE_1LA1RB_0LB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0RF_0LD---_1RE0LE_0RF0LE_1RA1LB_0RB0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F G [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
