(* CTL7D_071.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 71) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_071_00 : ~halts (TM_from_str "1RB0LF_0RC0LG_1RD0LA_1LE0RF_1LB0LD_0RC0LE_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0RG_1LD0RA_1RE0LF_1RB0RD_0LC0RE_0RC---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_071_01 : ~halts (TM_from_str "1RB0LF_0RC0RA_0LC0RD_1LE1LG_1LA0LD_0RG1LE_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LA_0RC0LD_1RE1RG_1RA0RD_0LG1RE_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_071_02 : ~halts (TM_from_str "1RB0LF_0RC0RA_0RD0RA_1LE0LG_0LD1RA_1LA0LG_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LA_0LD0LA_1RE0RG_0RD1LA_1RA0RG_1RF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_071_03 : ~halts (TM_from_str "1RB0LF_0RC0RA_1RD0RG_1LD0LE_0LF1LF_1LA1LC_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LA_1LD0LG_1RD0RE_0RF1RF_1RA1RC_1LB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_071_04 : ~halts (TM_from_str "1RB0LF_0RC0RA_1RD1RG_1LE0RA_1LA0LE_0LE0LF_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LA_1LD1LG_1RE0LA_1RA0RE_0RE0RF_0LE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_071_05 : ~halts (TM_from_str "1RB0LF_0RC0RD_1LA0LA_1RE0RA_0LF1RG_1LC1LF_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LD_1RA0RA_1LE0LA_0RF1LG_1RC1RF_---1LB") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_071_06 : ~halts (TM_from_str "1RB0LF_0RC0RD_1LA0LA_1RE0RA_1LA0RG_1LC1LF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LD_1RA0RA_1LE0LA_1RA0LG_1RC1RF_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_071_07 : ~halts (TM_from_str "1RB0LF_0RC0RD_1LA0LG_1LE1RE_0RA---_0LC1LA_0RE1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LD_1RA0RG_1RE1LE_0LA---_0RC1RA_0LE1RF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_071_08 : ~halts (TM_from_str "1RB0LF_0RC0RD_1LA1RB_1LE1RC_0RD0LD_0LG---_0RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LD_1RA1LB_1RE1LC_0LD0RD_0RG---_0LA0RE") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_071_09 : ~halts (TM_from_str "1RB0LF_0RC0RD_1LD---_1RE1LA_1RG0LD_1LE1LF_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LD_1RD---_1LE1RA_1LG0RD_1RE1RF_0LA1LG") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_071_10 : ~halts (TM_from_str "1RB0LF_0RC0RE_0RD0LA_1LC1RE_1RD1RA_0LG1LA_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LE_0LD0RA_1RC1LE_1LD1LA_0RG1RA_1RA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_071_11 : ~halts (TM_from_str "1RB0LF_0RC0RE_0RD0LA_1LC1RE_1RD1RA_1LG1LA_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LE_0LD0RA_1RC1LE_1LD1LA_1RG1RA_1LA---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_071_12 : ~halts (TM_from_str "1RB0LF_0RC0RE_1LD0LD_1RE1LD_0RA1RF_0LG1RE_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LE_1RD0RD_1LE1RD_0LA1LF_0RG1LE_---1RC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_071_13 : ~halts (TM_from_str "1RB0LF_0RC0RE_1LD1LC_0LE0LG_1LE1RA_1RA0LA_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LE_1RD1RC_0RE0RG_1RE1LA_1LA0RA_---1RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_071_14 : ~halts (TM_from_str "1RB0LF_0RC0RE_1LD1LC_1RB0LG_1LE1RA_1RA0LA_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LE_1RD1RC_1LB0RG_1RE1LA_1LA0RA_---1RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_071_15 : ~halts (TM_from_str "1RB0LF_0RC0RF_1LD1LC_0RE0LE_1RG1LA_1LC0RD_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LF_1RD1RC_0LE0RE_1LG1RA_1RC0LD_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_071_16 : ~halts (TM_from_str "1RB0LF_0RC0RF_1RD1RG_1RE0LA_1LF---_1LF0LG_1RB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LF_1LD1LG_1LE0RA_1RF---_1RF0RG_1LB1RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_071_17 : ~halts (TM_from_str "1RB0LF_0RC0RG_0LD0RD_1RE1LA_1LD---_1RC0LA_1RB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LG_0RD0LD_1LE1RA_1RD---_1LC0RA_1LB0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_071_18 : ~halts (TM_from_str "1RB0LF_0RC0RG_0RD---_0RE1LE_1LF1RB_1LA0LA_1RD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LG_0LD---_0LE1RE_1RF1LB_1RA0RA_1LD0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_071_19 : ~halts (TM_from_str "1RB0LF_0RC0RG_0RD0LC_1RE---_1LA0RA_1LE0LB_0LF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LG_0LD0RC_1LE---_1RA0LA_1RE0RB_0RF0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_071_20 : ~halts (TM_from_str "1RB0LF_0RC0RG_0RD0LC_1RE---_1LA0RA_1LE0LB_0LF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LG_0LD0RC_1LE---_1RA0LA_1RE0RB_0RF1RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_071_21 : ~halts (TM_from_str "1RB0LF_0RC0RG_0RD1RE_1LB---_1LA0RA_1LE0LB_0LF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LG_0LD1LE_1RB---_1RA0LA_1RE0RB_0RF1RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_071_22 : ~halts (TM_from_str "1RB0LF_0RC0RG_0RD1RE_1RE---_1LA0RA_1LE0LB_0LF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LG_0LD1LE_1LE---_1RA0LA_1RE0RB_0RF0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_071_23 : ~halts (TM_from_str "1RB0LF_0RC0RG_1RD---_1LE1LA_1LD1LF_0LD0RF_1RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LG_1LD---_1RE1RA_1RD1RF_0RD0LF_1LA1LG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_071_24 : ~halts (TM_from_str "1RB0LF_0RC0RG_1RD---_1RE1LA_1LE1LF_0LD1LD_1RA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LG_1LD---_1LE1RA_1RE1RF_0RD1RD_1LA0LG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
