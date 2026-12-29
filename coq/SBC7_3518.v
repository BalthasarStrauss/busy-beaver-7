(* SBC7_3518.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3518) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3518_00 : ~halts (TM_from_str "1RB0LE_1LB0RC_0LA1RD_1LA1RB_1LF0LG_1LC0LC_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RB0LC_0RA1LD_1RA1LB_1RF0RG_1RC0RC_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3518_01 : ~halts (TM_from_str "1RB0LE_1LB0RC_0LA1RD_1LA1RB_1LF0LG_1LC0LC_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RB0LC_0RA1LD_1RA1LB_1RF0RG_1RC0RC_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3518_02 : ~halts (TM_from_str "1RB0LE_1LB0RC_0LA1RD_1LA1RB_1LF0LG_1LC0LC_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RB0LC_0RA1LD_1RA1LB_1RF0RG_1RC0RC_1LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3518_03 : ~halts (TM_from_str "1RB0LE_1LB0RC_0LA1RD_1LA1RB_1LF0LG_1LC0LC_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RB0LC_0RA1LD_1RA1LB_1RF0RG_1RC0RC_1LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3518_04 : ~halts (TM_from_str "1RB0LE_1LB0RC_0LA1RD_1LA1RB_1LF0LG_1LG0LC_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RB0LC_0RA1LD_1RA1LB_1RF0RG_1RG0RC_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3518_05 : ~halts (TM_from_str "1RB0LE_1LB0RC_0LA1RD_1LA1RB_1LF0LG_1RB0LC_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RB0LC_0RA1LD_1RA1LB_1RF0RG_1LB0RC_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3518_06 : ~halts (TM_from_str "1RB0LE_1LB0RC_0LA1RD_1LA1RB_1LF0LG_1RB0LC_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RB0LC_0RA1LD_1RA1LB_1RF0RG_1LB0RC_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3518_07 : ~halts (TM_from_str "1RB0LE_1LB0RC_0LA1RD_1LA1RB_1LF0LG_1RB0LC_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RB0LC_0RA1LD_1RA1LB_1RF0RG_1LB0RC_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3518_08 : ~halts (TM_from_str "1RB0LE_1LB0RC_0LA1RD_1LA1RB_1LF0LG_1RB0LC_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RB0LC_0RA1LD_1RA1LB_1RF0RG_1LB0RC_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3518_09 : ~halts (TM_from_str "1RB0LE_1LB0RC_0LA1RD_1LA1RB_1LF0LG_1RB0LC_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RB0LC_0RA1LD_1RA1LB_1RF0RG_1LB0RC_1LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3518_10 : ~halts (TM_from_str "1RB0LE_1LB0RC_0LA1RD_1LA1RB_1LF0LG_1RB0LC_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RB0LC_0RA1LD_1RA1LB_1RF0RG_1LB0RC_1LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3518_11 : ~halts (TM_from_str "1RB0LE_1LB0RC_0LA1RD_1LA1RB_1LF0LG_1RD0LC_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RB0LC_0RA1LD_1RA1LB_1RF0RG_1LD0RC_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3518_12 : ~halts (TM_from_str "1RB0LE_1LB0RC_0LA1RD_1LA1RB_1LF0LG_1RD0LC_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RB0LC_0RA1LD_1RA1LB_1RF0RG_1LD0RC_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3518_13 : ~halts (TM_from_str "1RB0LE_1LB0RC_0LA1RD_1LA1RB_1LF0LG_1RD0LC_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RB0LC_0RA1LD_1RA1LB_1RF0RG_1LD0RC_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3518_14 : ~halts (TM_from_str "1RB0LE_1LB0RC_0LA1RD_1LA1RB_1LF0LG_1RD0LC_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RB0LC_0RA1LD_1RA1LB_1RF0RG_1LD0RC_1LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
