(* SBC7_3971.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3971) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3971_00 : ~halts (TM_from_str "1RB0LF_1LC0RB_0RE0LD_1LA0LC_1RD1RB_1LD1LG_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LB_0LE0RD_1RA0RC_1LD1LB_1RD1RG_1RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3971_01 : ~halts (TM_from_str "1RB0LF_1LC0RB_0RE0LD_1LA0LC_1RG1RB_1LD0RA_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LB_0LE0RD_1RA0RC_1LG1LB_1RD0LA_---0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3971_02 : ~halts (TM_from_str "1RB0LF_1LC0RB_0RE0LD_1LA0LC_1RG1RB_1LD0RB_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LB_0LE0RD_1RA0RC_1LG1LB_1RD0LB_---0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3971_03 : ~halts (TM_from_str "1RB0LF_1LC0RB_0RE0LD_1LA0LG_---1RB_1LG0RA_1LA1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LB_0LE0RD_1RA0RG_---1LB_1RG0LA_1RA1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3971_04 : ~halts (TM_from_str "1RB0LF_1LC0RB_0RE0LD_1LA0LG_---1RB_1LG0RB_1LA1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LB_0LE0RD_1RA0RG_---1LB_1RG0LB_1RA1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3971_05 : ~halts (TM_from_str "1RB0LF_1LC0RB_0RE0LD_1LA0LG_---1RB_1LG1LD_1LA1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LB_0LE0RD_1RA0RG_---1LB_1RG1RD_1RA1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3971_06 : ~halts (TM_from_str "1RB0LF_1LC0RB_0RE0LD_1LA0LG_1LD1RB_0LC0RG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LB_0LE0RD_1RA0RG_1RD1LB_0RC0LG_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3971_07 : ~halts (TM_from_str "1RB0LF_1LC0RB_0RE0LD_1LA0LG_1LD1RB_0LC1RE_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LB_0LE0RD_1RA0RG_1RD1LB_0RC1LE_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3971_08 : ~halts (TM_from_str "1RB0LF_1LC0RB_0RE0LD_1LA0LG_1LD1RB_0LC1RE_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LB_0LE0RD_1RA0RG_1RD1LB_0RC1LE_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_3971_09 : ~halts (TM_from_str "1RB0LF_1LC0RB_0RE0LD_1LA0LG_1LD1RB_1LD0LC_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LB_0LE0RD_1RA0RG_1RD1LB_1RD0RC_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat B C A (@nil Sym) (@nil Sym) [1;0;1;0] (@nil Sym) [0;0;1;0;1;0] [1;0;1;0;1;0] [1;0;1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3971_10 : ~halts (TM_from_str "1RB0LF_1LC0RB_0RE0LD_1LA0LG_1LD1RB_1RF1LD_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LB_0LE0RD_1RA0RG_1RD1LB_1LF1RD_---0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3971_11 : ~halts (TM_from_str "1RB0LF_1LC0RB_0RE0LD_1LA0RB_1LD1RB_0LC1LG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LB_0LE0RD_1RA0LB_1RD1LB_0RC1RG_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3971_12 : ~halts (TM_from_str "1RB0LF_1LC0RB_0RE0LD_1LA0RC_1LD1RB_0LC0LG_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LB_0LE0RD_1RA0LC_1RD1LB_0RC0RG_1LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3971_13 : ~halts (TM_from_str "1RB0LF_1LC0RB_0RE0LD_1LA0RC_1LD1RB_0LC1LG_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LB_0LE0RD_1RA0LC_1RD1LB_0RC1RG_1LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3971_14 : ~halts (TM_from_str "1RB0LF_1LC0RB_0RE0LD_1LA0RE_1LD1RB_0LC1LG_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LB_0LE0RD_1RA0LE_1RD1LB_0RC1RG_1LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
