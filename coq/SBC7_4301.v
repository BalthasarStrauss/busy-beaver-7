(* SBC7_4301.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4301) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_4301_00 : ~halts (TM_from_str "1RB0LG_0LC1LA_0RD1LB_1RE1RE_1LF1RC_---1LB_1LD0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC1RA_0LD1RB_1LE1LE_1RF1LC_---1RB_1RD0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D B A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;0;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4301_01 : ~halts (TM_from_str "1RB0LG_0LC1LA_0RE0LD_1LE---_1RF0LB_1LC0RB_0RG0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC1RA_0LE0RD_1RE---_1LF0RB_1RC0LB_0LG0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4301_02 : ~halts (TM_from_str "1RB0LG_0LC1LA_0RE0LD_1LE---_1RF0LB_1LC0RB_0RG0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC1RA_0LE0RD_1RE---_1LF0RB_1RC0LB_0LG0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4301_03 : ~halts (TM_from_str "1RB0LG_0LC1LA_0RE0LD_1LE---_1RF1RB_1LC0RB_0LC0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC1RA_0LE0RD_1RE---_1LF1LB_1RC0LB_0RC0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4301_04 : ~halts (TM_from_str "1RB0LG_0LC1LA_0RE0LD_1LE---_1RF1RB_1LC0RB_0LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC1RA_0LE0RD_1RE---_1LF1LB_1RC0LB_0RC0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4301_05 : ~halts (TM_from_str "1RB0LG_0LC1LA_0RF0LD_0LE0RD_1RC1LB_1LD0RD_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC1RA_0LF0RD_0RE0LD_1LC1RB_1RD0LD_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4301_06 : ~halts (TM_from_str "1RB0LG_0LC1LA_0RF0LD_0LE0RD_1RC1LB_1LD0RD_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC1RA_0LF0RD_0RE0LD_1LC1RB_1RD0LD_1RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4301_07 : ~halts (TM_from_str "1RB0LG_0LC1LA_0RF0LD_0LE0RD_1RC1LB_1LD0RD_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC1RA_0LF0RD_0RE0LD_1LC1RB_1RD0LD_1LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4301_08 : ~halts (TM_from_str "1RB0LG_0LC1LA_0RF0LD_0LE0RD_1RC1LB_1LD0RD_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC1RA_0LF0RD_0RE0LD_1LC1RB_1RD0LD_1LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4301_09 : ~halts (TM_from_str "1RB0LG_0LC1LA_0RF0LD_0LE0RE_1RC1LB_1LD0LG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC1RA_0LF0RD_0RE0LE_1LC1RB_1RD0RG_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4301_10 : ~halts (TM_from_str "1RB0LG_0LC1LA_0RF0LD_0LE0RE_1RC1LB_1LD1LE_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC1RA_0LF0RD_0RE0LE_1LC1RB_1RD1RE_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4301_11 : ~halts (TM_from_str "1RB0LG_0LC1LA_0RF0LD_0LE0RE_1RC1LB_1LD1LE_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC1RA_0LF0RD_0RE0LE_1LC1RB_1RD1RE_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4301_12 : ~halts (TM_from_str "1RB0LG_0LC1LA_0RF0LD_0LE0RE_1RC1LB_1LD1LE_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC1RA_0LF0RD_0RE0LE_1LC1RB_1RD1RE_1RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4301_13 : ~halts (TM_from_str "1RB0LG_0LC1LA_0RF0LD_0LE0RE_1RC1LB_1LD1LE_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC1RA_0LF0RD_0RE0LE_1LC1RB_1RD1RE_1LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4301_14 : ~halts (TM_from_str "1RB0LG_0LC1LA_0RF0LD_0LE0RE_1RC1LB_1LD1LE_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC1RA_0LF0RD_0RE0LE_1LC1RB_1RD1RE_1LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.
