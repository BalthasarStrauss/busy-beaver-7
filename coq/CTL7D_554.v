(* CTL7D_554.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 554) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_554_00 : ~halts (TM_from_str "1RB0RB_1RC1RB_1LD1LA_0RB1LE_1LD1LF_0LE0LG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC1LB_1RD1RA_0LB1RE_1RD1RF_0RE0RG_---0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_554_01 : ~halts (TM_from_str "1RB0RB_1RC1RB_1RD0LF_0RE0LD_1RF1RA_1LD1LG_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC1LB_1LD0RF_0LE0RD_1LF1LA_1RD1RG_---1RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_554_02 : ~halts (TM_from_str "1RB0RB_1RC1RB_1RD0RA_1LE0LC_1LG1LF_0LD0LF_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC1LB_1LD0LA_1RE0RC_1RG1RF_0RD0RF_1LC---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_554_03 : ~halts (TM_from_str "1RB0RB_1RC1RD_0LD0RF_1RA1LE_1LB0LE_1RA0RG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC1LD_0RD0LF_1LA1RE_1RB0RE_1LA0LG_0LE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_554_04 : ~halts (TM_from_str "1RB0RB_1RC1RE_1LD1RF_1LE0LD_1LA0LC_0LA0RG_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC1LE_1RD1LF_1RE0RD_1RA0RC_0RA0LG_0LB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_554_05 : ~halts (TM_from_str "1RB0RB_1RC1RE_1RD0RA_1LE1RG_0LA0LF_1LB0LD_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC1LE_1LD0LA_1RE1LG_0RA0RF_1RB0RD_1RE---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_554_06 : ~halts (TM_from_str "1RB0RB_1RC1RF_1LD0LD_1LE0LC_1RA1LG_0RB0RD_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC1LF_1RD0RD_1RE0RC_1LA1RG_0LB0LD_1RF---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_554_07 : ~halts (TM_from_str "1RB0RB_1RC1RF_1LD0LE_1RB1LC_1LC1LG_---1RB_0RF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC1LF_1RD0RE_1LB1RC_1RC1RG_---1LB_0LF1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_554_08 : ~halts (TM_from_str "1RB0RB_1RC1RF_1LD1LD_1LF0LE_0LG1LC_1RA0LC_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC1LF_1RD1RD_1RF0RE_0RG1RC_1LA0RC_---1RA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_554_09 : ~halts (TM_from_str "1RB0RB_1RC1RF_1LD1LE_1RA0LC_0LD0LF_0RC1RG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC1LF_1RD1RE_1LA0RC_0RD0RF_0LC1LG_0LE---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_554_10 : ~halts (TM_from_str "1RB0RB_1RC1RF_1LD1RA_0LE0LD_1LA1LE_1RG1RB_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC1LF_1RD1LA_0RE0RD_1RA1RE_1LG1LB_0RA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_554_11 : ~halts (TM_from_str "1RB0RB_1RC1RF_1LD1RA_0LE0LD_1RE1LC_0RG1RF_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC1LF_1RD1LA_0RE0RD_1LE1RC_0LG1LF_1RB---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_554_12 : ~halts (TM_from_str "1RB0RB_1RC1RF_1LD1RA_0LE0LD_1RE1LC_1RG1RF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC1LF_1RD1LA_0RE0RD_1LE1RC_1LG1LF_1LA---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_554_13 : ~halts (TM_from_str "1RB0RB_1RC1RG_1LD1LD_1RG1LE_0LC1LF_0LD---_0RB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC1LG_1RD1RD_1LG1RE_0RC1RF_0RD---_0LB0LA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_554_14 : ~halts (TM_from_str "1RB0RB_1RC1RG_1LD1RA_1RA0LE_0LD0LF_1RF1LE_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC1LG_1RD1LA_1LA0RE_0RD0RF_1LF1RE_0LD---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_554_15 : ~halts (TM_from_str "1RB0RB_1RC1RG_1LD1RC_0RA0LE_0LD1LF_0LD0LB_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC1LG_1RD1LC_0LA0RE_0RD1RF_0RD0RB_1LA---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_554_16 : ~halts (TM_from_str "1RB0RB_1RC1RG_1RD1LE_0LC1LF_1RG1LD_0LE---_0RB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC1LG_1LD1RE_0RC1RF_1LG1RD_0RE---_0LB0LA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_554_17 : ~halts (TM_from_str "1RB0RC_0LA---_0LD1RG_0RE0LF_1LF1RE_1LD1LG_1LC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RA---_0RD1LG_0LE0RF_1RF1LE_1RD1RG_1RC1LA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_554_18 : ~halts (TM_from_str "1RB0RC_0LA---_0RD1RC_1LE1LG_1LF0LD_0RC1LE_1LA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RA---_0LD1LC_1RE1RG_1RF0RD_0LC1RE_1RA0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_554_19 : ~halts (TM_from_str "1RB0RC_0LA---_1LD0LA_0LE1LD_1RF0LF_0RG1LA_1LC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RA---_1RD0RA_0RE1RD_1LF0RF_0LG1RA_1RC0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_554_20 : ~halts (TM_from_str "1RB0RC_0LA---_1LD0RD_0LE1LC_0RF0LD_1RG0RA_0RC1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RA---_1RD0LD_0RE1RC_0LF0RD_1LG0LA_0LC1LF") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_554_21 : ~halts (TM_from_str "1RB0RC_0LA---_1LD1RF_1LE0LE_1RF0LD_0RB1RG_1LA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RA---_1RD1LF_1RE0RE_1LF0RD_0LB1LG_1RA0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_554_22 : ~halts (TM_from_str "1RB0RC_0LA---_1RD1RA_0RE1RG_1LF0RC_1LD1LE_1LF0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RA---_1LD1LA_0LE1LG_1RF0LC_1RD1RE_1RF0RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_554_23 : ~halts (TM_from_str "1RB0RC_0LA0LB_1RD0LC_1RE1RA_1LF1RA_1LB1LG_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RA0RB_1LD0RC_1LE1LA_1RF1LA_1RB1RG_---1RF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_554_24 : ~halts (TM_from_str "1RB0RC_0LA0LF_1RD---_1RE0RA_1LB0LG_0LE0LF_1RC0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RA0RF_1LD---_1LE0LA_1RB0RG_0RE0RF_1LC0LB") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
