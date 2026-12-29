(* CTL7D_267.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 267) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_267_00 : ~halts (TM_from_str "1RB1RC_1LC0LD_0RA1LB_1LE1RC_1RF0LD_0LG1RE_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0RD_0LA1RB_1RE1LC_1LF0RD_0RG1LE_---1RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_267_01 : ~halts (TM_from_str "1RB1RC_1LC0LD_0RA1LB_1LE1RC_1RF0LD_0LG1RE_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0RD_0LA1RB_1RE1LC_1LF0RD_0RG1LE_---1RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_267_02 : ~halts (TM_from_str "1RB1RC_1LC0LD_0RA1LB_1LE1RC_1RF0LD_0LG1RE_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0RD_0LA1RB_1RE1LC_1LF0RD_0RG1LE_---1RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_267_03 : ~halts (TM_from_str "1RB1RC_1LC0LD_0RA1LB_1LE1RC_1RF0LD_0LG1RE_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0RD_0LA1RB_1RE1LC_1LF0RD_0RG1LE_---1RF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_267_04 : ~halts (TM_from_str "1RB1RC_1LC0LD_0RA1LB_1LE1RC_1RF0LD_0LG1RE_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0RD_0LA1RB_1RE1LC_1LF0RD_0RG1LE_---1LA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_267_05 : ~halts (TM_from_str "1RB1RC_1LC0LD_0RA1LB_1LE1RC_1RF0LD_0LG1RE_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0RD_0LA1RB_1RE1LC_1LF0RD_0RG1LE_---1LB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_267_06 : ~halts (TM_from_str "1RB1RC_1LC0LD_0RA1LB_1LE1RC_1RF0LD_0LG1RE_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0RD_0LA1RB_1RE1LC_1LF0RD_0RG1LE_---1LC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_267_07 : ~halts (TM_from_str "1RB1RC_1LC0LD_0RA1LB_1LE1RC_1RF0LD_0LG1RE_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0RD_0LA1RB_1RE1LC_1LF0RD_0RG1LE_---1LD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_267_08 : ~halts (TM_from_str "1RB1RC_1LC0LD_0RA1LB_1LE1RC_1RF0LD_0LG1RE_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0RD_0LA1RB_1RE1LC_1LF0RD_0RG1LE_---1LE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_267_09 : ~halts (TM_from_str "1RB1RC_1LC0LD_0RA1LB_1LE1RC_1RF0LD_0LG1RE_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0RD_0LA1RB_1RE1LC_1LF0RD_0RG1LE_---1LF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_267_10 : ~halts (TM_from_str "1RB1RC_1LC0LD_0RA1LB_1LE1RC_1RF0LD_0RG1RE_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0RD_0LA1RB_1RE1LC_1LF0RD_0LG1LE_0RA---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_267_11 : ~halts (TM_from_str "1RB1RC_1LC0LD_0RA1LB_1LE1RC_1RF0LD_0RG1RE_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0RD_0LA1RB_1RE1LC_1LF0RD_0LG1LE_0RB---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_267_12 : ~halts (TM_from_str "1RB1RC_1LC0LD_0RA1LB_1LE1RC_1RF0LD_0RG1RE_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0RD_0LA1RB_1RE1LC_1LF0RD_0LG1LE_0RC---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_267_13 : ~halts (TM_from_str "1RB1RC_1LC0LD_0RA1LB_1LE1RC_1RF0LD_0RG1RE_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0RD_0LA1RB_1RE1LC_1LF0RD_0LG1LE_0RD---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_267_14 : ~halts (TM_from_str "1RB1RC_1LC0LD_0RA1LB_1LE1RC_1RF0LD_0RG1RE_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0RD_0LA1RB_1RE1LC_1LF0RD_0LG1LE_0RE---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_267_15 : ~halts (TM_from_str "1RB1RC_1LC0LD_0RA1LB_1LE1RC_1RF0LD_0RG1RE_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0RD_0LA1RB_1RE1LC_1LF0RD_0LG1LE_0RF---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_267_16 : ~halts (TM_from_str "1RB1RC_1LC0LD_0RA1LB_1LE1RC_1RF0LD_0RG1RE_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0RD_0LA1RB_1RE1LC_1LF0RD_0LG1LE_0LA---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_267_17 : ~halts (TM_from_str "1RB1RC_1LC0LD_0RA1LB_1LE1RC_1RF0LD_0RG1RE_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0RD_0LA1RB_1RE1LC_1LF0RD_0LG1LE_0LB---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_267_18 : ~halts (TM_from_str "1RB1RC_1LC0LD_0RA1LB_1LE1RC_1RF0LD_0RG1RE_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0RD_0LA1RB_1RE1LC_1LF0RD_0LG1LE_0LC---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_267_19 : ~halts (TM_from_str "1RB1RC_1LC0LD_0RA1LB_1LE1RC_1RF0LD_0RG1RE_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0RD_0LA1RB_1RE1LC_1LF0RD_0LG1LE_0LD---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_267_20 : ~halts (TM_from_str "1RB1RC_1LC0LD_0RA1LB_1LE1RC_1RF0LD_0RG1RE_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0RD_0LA1RB_1RE1LC_1LF0RD_0LG1LE_0LE---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_267_21 : ~halts (TM_from_str "1RB1RC_1LC0LD_0RA1LB_1LE1RC_1RF0LD_0RG1RE_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0RD_0LA1RB_1RE1LC_1LF0RD_0LG1LE_0LF---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_267_22 : ~halts (TM_from_str "1RB1RC_1LC0LD_0RA1LB_1LE1RC_1RF0LD_0RG1RE_0RG---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0RD_0LA1RB_1RE1LC_1LF0RD_0LG1LE_0LG---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_267_23 : ~halts (TM_from_str "1RB1RC_1LC0LD_0RA1LB_1LE1RC_1RF0LD_0RG1RE_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0RD_0LA1RB_1RE1LC_1LF0RD_0LG1LE_1RA---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_267_24 : ~halts (TM_from_str "1RB1RC_1LC0LD_0RA1LB_1LE1RC_1RF0LD_0RG1RE_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0RD_0LA1RB_1RE1LC_1LF0RD_0LG1LE_1RB---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
