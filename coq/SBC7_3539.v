(* SBC7_3539.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3539) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3539_00 : ~halts (TM_from_str "1RB0LE_1LC0RA_0RA0LD_1LE1LG_1RB0LF_0LC0RF_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LA_0LA0RD_1RE1RG_1LB0RF_0RC0LF_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3539_01 : ~halts (TM_from_str "1RB0LE_1LC0RA_0RA0LD_1LE1LG_1RB0LF_0LC1RC_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LA_0LA0RD_1RE1RG_1LB0RF_0RC1LC_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3539_02 : ~halts (TM_from_str "1RB0LE_1LC0RA_0RA0LD_1LE1RC_1LF0LG_1LG0RD_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LA_0LA0RD_1RE1LC_1RF0RG_1RG0LD_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3539_03 : ~halts (TM_from_str "1RB0LE_1LC0RA_0RC1RD_1LA0RB_1LF0LG_0LA0LF_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LA_0LC1LD_1RA0LB_1RF0RG_0RA0RF_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3539_04 : ~halts (TM_from_str "1RB0LE_1LC0RA_0RC1RD_1LA0RB_1LF0RA_0LA0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LA_0LC1LD_1RA0LB_1RF0LA_0RA0RG_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3539_05 : ~halts (TM_from_str "1RB0LE_1LC0RA_0RC1RD_1LA0RB_1LF1LG_0LA0LF_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LA_0LC1LD_1RA0LB_1RF1RG_0RA0RF_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3539_06 : ~halts (TM_from_str "1RB0LE_1LC0RA_0RC1RD_1LA0RB_1LF1LG_0LA0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LA_0LC1LD_1RA0LB_1RF1RG_0RA0RG_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3539_07 : ~halts (TM_from_str "1RB0LE_1LC0RA_0RC1RD_1LA0RB_1LF1LG_0RE0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LA_0LC1LD_1RA0LB_1RF1RG_0LE0RG_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3539_08 : ~halts (TM_from_str "1RB0LE_1LC0RA_0RE0LD_1LE0LG_1RB0LF_0LC0RD_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LA_0LE0RD_1RE0RG_1LB0RF_0RC0LD_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3539_09 : ~halts (TM_from_str "1RB0LE_1LC0RA_0RE0LD_1LE0RA_1RB0LF_0LC0LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LA_0LE0RD_1RE0LA_1LB0RF_0RC0RG_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3539_10 : ~halts (TM_from_str "1RB0LE_1LC0RA_0RE0LD_1LE0RA_1RB0LF_0LC0LG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LA_0LE0RD_1RE0LA_1LB0RF_0RC0RG_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3539_11 : ~halts (TM_from_str "1RB0LE_1LC0RA_0RE0LD_1LE0RA_1RB0LF_0LC0LG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LA_0LE0RD_1RE0LA_1LB0RF_0RC0RG_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3539_12 : ~halts (TM_from_str "1RB0LE_1LC0RA_0RE0LD_1LE0RA_1RB0LF_0LC0LG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LA_0LE0RD_1RE0LA_1LB0RF_0RC0RG_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3539_13 : ~halts (TM_from_str "1RB0LE_1LC0RA_0RE0LD_1LE0RA_1RB0LF_0LC0LG_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LA_0LE0RD_1RE0LA_1LB0RF_0RC0RG_1LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3539_14 : ~halts (TM_from_str "1RB0LE_1LC0RA_0RE0LD_1LE0RA_1RB0LF_0LC0LG_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LA_0LE0RD_1RE0LA_1LB0RF_0RC0RG_1LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
