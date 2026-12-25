(* CTL7D_396.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 396) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_396_00 : ~halts (TM_from_str "1RB0LF_0RC0LE_0RD1LC_1LE0LA_1LF1LG_1LB1LC_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0RE_0LD1RC_1RE0RA_1RF1RG_1RB1RC_---0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_396_01 : ~halts (TM_from_str "1RB0LF_0RC0LE_1RD1RB_0LB1RG_1LF1LB_0LB1LA_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0RE_1LD1LB_0RB1LG_1RF1RB_0RB1RA_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_396_02 : ~halts (TM_from_str "1RB0LF_0RC0LF_0LC1RD_0RE0RF_1LF1LG_1LB0LA_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0RF_0RC1LD_0LE0LF_1RF1RG_1RB0RA_0RE---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_396_03 : ~halts (TM_from_str "1RB0LF_0RC0LF_1RD1RG_1LE0LF_0RC1LA_1LA0LD_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0RF_1LD1LG_1RE0RF_0LC1RA_1RA0RD_0LB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_396_04 : ~halts (TM_from_str "1RB0LF_0RC0LG_0RD1RD_1RE0LB_0LA0RA_1LA1LF_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0RG_0LD1LD_1LE0RB_0RA0LA_1RA1RF_---1LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_396_05 : ~halts (TM_from_str "1RB0LF_0RC0LG_1RD0LB_1RE1LD_1LA0RG_0LA1LE_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0RG_1LD0RB_1LE1RD_1RA0LG_0RA1RE_---1LB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_396_06 : ~halts (TM_from_str "1RB0LF_0RC0LG_1RD1RD_1RE1LD_1LA0RG_0LA1LE_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0RG_1LD1LD_1LE1RD_1RA0LG_0RA1RE_---1LB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_396_07 : ~halts (TM_from_str "1RB0LF_0RC0RA_0LD0LG_1LE1RG_1LA1RF_1LA1LC_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LA_0RD0RG_1RE1LG_1RA1LF_1RA1RC_0LB---") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_396_08 : ~halts (TM_from_str "1RB0LF_0RC0RA_0LD0RD_1RE1LF_1LD---_1RB0LG_1RC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LA_0RD0LD_1LE1RF_1RD---_1LB0RG_1LC0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_396_09 : ~halts (TM_from_str "1RB0LF_0RC0RA_0RD---_1LE1RD_1RF0LE_1LA0RG_1LD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LA_0LD---_1RE1LD_1LF0RE_1RA0LG_1RD1RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_396_10 : ~halts (TM_from_str "1RB0LF_0RC0RA_0RD0LG_1RE1RF_1LA0LE_1LE0RG_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LA_0LD0RG_1LE1LF_1RA0RE_1RE0LG_0RF---") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_396_11 : ~halts (TM_from_str "1RB0LF_0RC0RA_0RD0RA_1LE0LD_1LA0LG_1LA1LC_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LA_0LD0LA_1RE0RD_1RA0RG_1RA1RC_0RB---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_396_12 : ~halts (TM_from_str "1RB0LF_0RC0RA_0RD0RC_1RE0RC_1LF1LE_1LA0LG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LA_0LD0LC_1LE0LC_1RF1RE_1RA0RG_0RE---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_396_13 : ~halts (TM_from_str "1RB0LF_0RC0RA_0RD0RC_1RE1LB_1LF1LE_1LA0LG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LA_0LD0LC_1LE1RB_1RF1RE_1RA0RG_0RE---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_396_14 : ~halts (TM_from_str "1RB0LF_0RC0RA_0RD1LA_1LC1LE_1LA0LD_1LA0LG_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LA_0LD1RA_1RC1RE_1RA0RD_1RA0RG_1RE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_396_15 : ~halts (TM_from_str "1RB0LF_0RC0RA_0RD1LC_1RE0RC_1LF1LE_1LA0LG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LA_0LD1RC_1LE0LC_1RF1RE_1RA0RG_0RE---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_396_16 : ~halts (TM_from_str "1RB0LF_0RC0RA_1LC1RD_0LG0LE_1RC1LF_1LA0LD_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LA_1RC1LD_0RG0RE_1LC1RF_1RA0RD_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_396_17 : ~halts (TM_from_str "1RB0LF_0RC0RA_1LD0LA_1LE1LC_0RA0LD_1LA0LG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LA_1RD0RA_1RE1RC_0LA0RD_1RA0RG_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_396_18 : ~halts (TM_from_str "1RB0LF_0RC0RA_1LD0RA_1LE0LG_0RB1LC_1LG---_0LA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LA_1RD0LA_1RE0RG_0LB1RC_1RG---_0RA1RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_396_19 : ~halts (TM_from_str "1RB0LF_0RC0RA_1LD0RC_0LE---_1LA1LE_1RA0LG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LA_1RD0LC_0RE---_1RA1RE_1LA0RG_---0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_396_20 : ~halts (TM_from_str "1RB0LF_0RC0RA_1LD0RC_0LE---_1LA1LE_1RA0LG_0LD0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LA_1RD0LC_0RE---_1RA1RE_1LA0RG_0RD0LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_396_21 : ~halts (TM_from_str "1RB0LF_0RC0RA_1LD0RC_0LE0LD_1LA1LE_1RA1LG_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LA_1RD0LC_0RE0RD_1RA1RE_1LA1RG_---0LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_396_22 : ~halts (TM_from_str "1RB0LF_0RC0RA_1LD0RG_0LE0LC_1LF0LC_1LA1LF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LA_1RD0LG_0RE0RC_1RF0RC_1RA1RF_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_396_23 : ~halts (TM_from_str "1RB0LF_0RC0RA_1LD0RG_0LE0LC_1RF0LC_1LA1LF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LA_1RD0LG_0RE0RC_1LF0RC_1RA1RF_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_396_24 : ~halts (TM_from_str "1RB0LF_0RC0RA_1LD0RG_1LE0LD_0LF1RE_1LA1RC_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LA_1RD0LG_1RE0RD_0RF1LE_1RA1LC_1RE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
