(* SBC7_5444.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5444) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_5444_00 : ~halts (TM_from_str "1RB0RC_1RC1LA_0RD1RF_0LE1RB_1LB1LD_0RD0RG_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_5444_01 : ~halts (TM_from_str "1RB0RC_1RC1LA_1LB1RD_0RF0RE_1LF---_0LG1RB_1LB1LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5444_02 : ~halts (TM_from_str "1RB0RC_1RC1LA_1LD0RB_1RC0LE_1LF0RB_1LD0LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1LC1RA_1RD0LB_1LC0RE_1RF0LB_1RD0RG_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5444_03 : ~halts (TM_from_str "1RB0RC_1RC1LA_1LD0RB_1RC0LE_1LF0RD_1LD0LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1LC1RA_1RD0LB_1LC0RE_1RF0LD_1RD0RG_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5444_04 : ~halts (TM_from_str "1RB0RC_1RC1LA_1LD0RB_1RC0LE_1LF1LA_1LD0LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1LC1RA_1RD0LB_1LC0RE_1RF1RA_1RD0RG_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5444_05 : ~halts (TM_from_str "1RB0RC_1RC1LA_1LD0RB_1RC0LE_1LF1LC_0RE0LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1LC1RA_1RD0LB_1LC0RE_1RF1RC_0LE0RG_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5444_06 : ~halts (TM_from_str "1RB0RC_1RC1LA_1LD0RB_1RC0LE_1LF1LC_1LD0LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1LC1RA_1RD0LB_1LC0RE_1RF1RC_1RD0RG_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_5444_07 : ~halts (TM_from_str "1RB0RC_1RC1LA_1LD1RF_1LB1LE_0LD1RB_0RE0RG_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_5444_08 : ~halts (TM_from_str "1RB0RC_1RC1LA_1LD1RG_0LF1LE_0RF0RF_1RB0LC_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_5444_09 : ~halts (TM_from_str "1RB0RC_1RC1LA_1LD1RG_0LF1LE_1LF0RF_1RB0LC_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_5444_10 : ~halts (TM_from_str "1RB0RC_1RC1LA_1RD0LE_1LB0RD_1LF0RC_1LC0LG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1LC1RA_1LD0RE_1RB0LD_1RF0LC_1RC0RG_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D F C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=01 d1=11 d1a=1 *)
Lemma sbc7_5444_11 : ~halts (TM_from_str "1RB0RC_1RC1LB_0LD0RE_1RA0LE_1RF1LD_1RG---_0RC0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B C E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=01 d1=11 d1a=1 *)
Lemma sbc7_5444_12 : ~halts (TM_from_str "1RB0RC_1RC1LB_0LD0RE_1RA0LE_1RF1LD_1RG---_1LC1RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B C E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_5444_13 : ~halts (TM_from_str "1RB0RC_1RC1LB_0LD1RF_1RA0LE_---1LD_1LB1RG_1RD1LA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5444_14 : ~halts (TM_from_str "1RB0RC_1RC1LB_0RD1LE_0LE1RF_1RD0LB_0RA0RG_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
