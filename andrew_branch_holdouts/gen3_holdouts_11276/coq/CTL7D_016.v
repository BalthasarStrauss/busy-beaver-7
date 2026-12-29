(* CTL7D_016.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 16) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_016_00 : ~halts (TM_from_str "1RB0LA_1LC1RB_0LG0LD_1RA1RE_1RF1LE_0LA0RB_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1LB_0RG0RD_1LA1LE_1LF1RE_0RA0LB_---0RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_016_01 : ~halts (TM_from_str "1RB0LA_1LC1RB_0LG0LD_1RA1RE_1RF1LE_0RD0RB_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1LB_0RG0RD_1LA1LE_1LF1RE_0LD0LB_---0RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_016_02 : ~halts (TM_from_str "1RB0LA_1LC1RB_0LG0LD_1RA1RE_1RF1LE_1LA0RB_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1LB_0RG0RD_1LA1LE_1LF1RE_1RA0LB_---0RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_016_03 : ~halts (TM_from_str "1RB0LA_1LC1RB_0LG0LD_1RA1RE_1RF1LE_1RD0RB_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1LB_0RG0RD_1LA1LE_1LF1RE_1LD0LB_---0RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_016_04 : ~halts (TM_from_str "1RB0LA_1LC1RD_0LG1LA_1RF0RE_1LB0RC_1RA0RF_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1LD_0RG1RA_1LF0LE_1RB0LC_1LA0LF_0RA---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_016_05 : ~halts (TM_from_str "1RB0LA_1LC1RD_0LG1LA_1RF0RE_1LB0RC_1RA0RF_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1LD_0RG1RA_1LF0LE_1RB0LC_1LA0LF_0RB---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_016_06 : ~halts (TM_from_str "1RB0LA_1LC1RD_0LG1LA_1RF0RE_1LB0RC_1RA0RF_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1LD_0RG1RA_1LF0LE_1RB0LC_1LA0LF_0RD---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_016_07 : ~halts (TM_from_str "1RB0LA_1LC1RD_0LG1LA_1RF0RE_1LB0RC_1RA0RF_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1LD_0RG1RA_1LF0LE_1RB0LC_1LA0LF_0RE---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_016_08 : ~halts (TM_from_str "1RB0LA_1LC1RD_0LG1LA_1RF0RE_1LB0RC_1RA0RF_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1LD_0RG1RA_1LF0LE_1RB0LC_1LA0LF_0RF---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_016_09 : ~halts (TM_from_str "1RB0LA_1LC1RD_0LG1LA_1RF0RE_1LB0RC_1RA0RF_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1LD_0RG1RA_1LF0LE_1RB0LC_1LA0LF_0LA---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_016_10 : ~halts (TM_from_str "1RB0LA_1LC1RD_0LG1LA_1RF0RE_1LB0RC_1RA0RF_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1LD_0RG1RA_1LF0LE_1RB0LC_1LA0LF_0LD---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_016_11 : ~halts (TM_from_str "1RB0LA_1LC1RD_0LG1LA_1RF0RE_1LB0RC_1RA0RF_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1LD_0RG1RA_1LF0LE_1RB0LC_1LA0LF_0LF---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_016_12 : ~halts (TM_from_str "1RB0LA_1LC1RD_0LG1LA_1RF0RE_1LB0RC_1RA0RF_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1LD_0RG1RA_1LF0LE_1RB0LC_1LA0LF_1RA---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_016_13 : ~halts (TM_from_str "1RB0LA_1LC1RD_0LG1LA_1RF0RE_1LB0RC_1RA0RF_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1LD_0RG1RA_1LF0LE_1RB0LC_1LA0LF_1RB---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_016_14 : ~halts (TM_from_str "1RB0LA_1LC1RD_0LG1LA_1RF0RE_1LB0RC_1RA0RF_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1LD_0RG1RA_1LF0LE_1RB0LC_1LA0LF_1RD---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_016_15 : ~halts (TM_from_str "1RB0LA_1LC1RD_0LG1LA_1RF0RE_1LB0RC_1RA0RF_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1LD_0RG1RA_1LF0LE_1RB0LC_1LA0LF_1RF---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_016_16 : ~halts (TM_from_str "1RB0LA_1LC1RD_0LG1LA_1RF0RE_1LB0RC_1RA0RF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1LD_0RG1RA_1LF0LE_1RB0LC_1LA0LF_1LA---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_016_17 : ~halts (TM_from_str "1RB0LA_1LC1RD_0LG1LA_1RF0RE_1LB0RC_1RA0RF_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1LD_0RG1RA_1LF0LE_1RB0LC_1LA0LF_1LB---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_016_18 : ~halts (TM_from_str "1RB0LA_1LC1RD_0LG1LA_1RF0RE_1LB0RC_1RA0RF_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1LD_0RG1RA_1LF0LE_1RB0LC_1LA0LF_1LD---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_016_19 : ~halts (TM_from_str "1RB0LA_1LC1RD_0LG1LA_1RF0RE_1LB0RC_1RA0RF_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1LD_0RG1RA_1LF0LE_1RB0LC_1LA0LF_1LF---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_016_20 : ~halts (TM_from_str "1RB0LA_1LC1RD_0RG1LA_1RF0RE_1LB0RC_1RA0RF_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1LD_0LG1RA_1LF0LE_1RB0LC_1LA0LF_0RA---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_016_21 : ~halts (TM_from_str "1RB0LA_1LC1RD_0RG1LA_1RF0RE_1LB0RC_1RA0RF_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1LD_0LG1RA_1LF0LE_1RB0LC_1LA0LF_1RD---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_016_22 : ~halts (TM_from_str "1RB0LA_1LC1RD_0RG1LA_1RF0RE_1LB0RC_1RA0RF_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1LD_0LG1RA_1LF0LE_1RB0LC_1LA0LF_1LB---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_016_23 : ~halts (TM_from_str "1RB0LA_1LC1RD_1LG1LA_1RF0RE_1LB0RC_1RA0RF_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1LD_1RG1RA_1LF0LE_1RB0LC_1LA0LF_0RA---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_016_24 : ~halts (TM_from_str "1RB0LA_1LC1RD_1LG1LA_1RF0RE_1LB0RC_1RA0RF_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1LD_1RG1RA_1LF0LE_1RB0LC_1LA0LF_0RB---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
