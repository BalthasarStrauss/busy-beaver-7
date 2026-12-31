(* SBC7_9656.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 9656) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9656_00 : ~halts (TM_from_str "1RB1LF_0LB1RC_0RD0LE_1LE0RE_0LA1LG_0LC1LE_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RB1LC_0LD0RE_1RE0LE_0RA1RG_0RC1RE_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9656_01 : ~halts (TM_from_str "1RB1LF_0LB1RC_0RD0LE_1LE0RE_0LA1RB_0LC0LG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RB1LC_0LD0RE_1RE0LE_0RA1LB_0RC0RG_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9656_02 : ~halts (TM_from_str "1RB1LF_0LB1RC_0RD0LE_1LE0RE_0LA1RB_0LC0LG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RB1LC_0LD0RE_1RE0LE_0RA1LB_0RC0RG_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9656_03 : ~halts (TM_from_str "1RB1LF_0LB1RC_0RD0LE_1LE0RE_0LA1RB_0LC1LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RB1LC_0LD0RE_1RE0LE_0RA1LB_0RC1RG_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_9656_04 : ~halts (TM_from_str "1RB1LF_0LB1RC_0RD0LE_1LE0RE_0LA1RB_0LC1LG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RB1LC_0LD0RE_1RE0LE_0RA1LB_0RC1RG_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9656_05 : ~halts (TM_from_str "1RB1LF_0LB1RC_0RD0LE_1LE0RE_0LA1RC_0LC0LG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RB1LC_0LD0RE_1RE0LE_0RA1LC_0RC0RG_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9656_06 : ~halts (TM_from_str "1RB1LF_0LB1RC_0RD0LE_1LE0RE_0LA1RC_0LC0LG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RB1LC_0LD0RE_1RE0LE_0RA1LC_0RC0RG_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9656_07 : ~halts (TM_from_str "1RB1LF_0LB1RC_0RD0LE_1LE0RE_0LA1RC_0LC0LG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RB1LC_0LD0RE_1RE0LE_0RA1LC_0RC0RG_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9656_08 : ~halts (TM_from_str "1RB1LF_0LB1RC_0RD0LE_1LE0RE_0LA1RC_0LC0LG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RB1LC_0LD0RE_1RE0LE_0RA1LC_0RC0RG_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9656_09 : ~halts (TM_from_str "1RB1LF_0LB1RC_0RD0LE_1LE0RE_0LA1RC_0LC1LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RB1LC_0LD0RE_1RE0LE_0RA1LC_0RC1RG_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9656_10 : ~halts (TM_from_str "1RB1LF_0LB1RC_0RD0LE_1LE0RE_0LA1RC_0LC1LG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RB1LC_0LD0RE_1RE0LE_0RA1LC_0RC1RG_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_9656_11 : ~halts (TM_from_str "1RB1LF_0LB1RC_0RD0LE_1LE0RE_0LA1RG_0LC0LG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RB1LC_0LD0RE_1RE0LE_0RA1LG_0RC0RG_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9656_12 : ~halts (TM_from_str "1RB1LF_0LB1RC_0RD0LE_1LE0RE_0LA1RG_0LC1LE_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RB1LC_0LD0RE_1RE0LE_0RA1LG_0RC1RE_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9656_13 : ~halts (TM_from_str "1RB1LF_0LB1RC_0RD0LE_1LE0RE_0LA1RG_0LC1LE_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RB1LC_0LD0RE_1RE0LE_0RA1LG_0RC1RE_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9656_14 : ~halts (TM_from_str "1RB1LF_0LB1RC_0RD0LE_1LE0RE_0LA1RG_0LC1LE_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RB1LC_0LD0RE_1RE0LE_0RA1LG_0RC1RE_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
