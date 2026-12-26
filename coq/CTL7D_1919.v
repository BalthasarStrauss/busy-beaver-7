(* CTL7D_1919.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1919) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1919_00 : ~halts (TM_from_str "1RB1RF_1RC1RC_1LD0LG_1LE1LD_0RA0LC_---1LC_1RG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1LC_1RD0RG_1RE1RD_0LA0RC_---1RC_1LG0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1919_01 : ~halts (TM_from_str "1RB1RF_1RC1RC_1LD0RA_1RA1LE_0LD0LB_1RG1RC_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1LC_1RD0LA_1LA1RE_0RD0RB_1LG1LC_---1RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1919_02 : ~halts (TM_from_str "1RB1RF_1RC1RD_1LB0RG_1LA0LE_0LD1LF_1LE0RA_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1LD_1RB0LG_1RA0RE_0RD1RF_1RE0LA_---0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1919_03 : ~halts (TM_from_str "1RB1RF_1RC1RD_1LB0RG_1RA0LE_0RF0LF_1LA1LD_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1LD_1RB0LG_1LA0RE_0LF0RF_1RA1RD_0LA---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1919_04 : ~halts (TM_from_str "1RB1RF_1RC1RD_1LD0LE_1RA0LC_0LC1LC_0RD1RG_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1LD_1RD0RE_1LA0RC_0RC1RC_0LD1LG_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1919_05 : ~halts (TM_from_str "1RB1RF_1RC1RD_1LD0LE_1RA0LC_1LC1LC_0RD1RG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1LD_1RD0RE_1LA0RC_1RC1RC_0LD1LG_0LD---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1919_06 : ~halts (TM_from_str "1RB1RF_1RC1RD_1LD0LE_1RA0LC_1RC1LC_0RB0RG_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1LD_1RD0RE_1LA0RC_1LC1RC_0LB0LG_1RD---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1919_07 : ~halts (TM_from_str "1RB1RF_1RC1RD_1LD0LF_0LE0LD_1RE1LC_1RC1RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1LD_1RD0RF_0RE0RD_1LE1RC_1LC1LG_0LA---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1919_08 : ~halts (TM_from_str "1RB1RF_1RC1RD_1LD1LA_0RA1RE_1LE0LC_0RG0RE_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1LD_1RD1RA_0LA1LE_1RE0RC_0LG0LE_---1LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1919_09 : ~halts (TM_from_str "1RB1RF_1RC1RE_0LD1LD_1LE0LC_1RA0LD_0RD1RG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1LE_0RD1RD_1RE0RC_1LA0RD_0LD1LG_0LE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1919_10 : ~halts (TM_from_str "1RB1RF_1RC1RE_0RD0RB_1LA---_1LF0LG_1LA1LE_1LE0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1LE_0LD0LB_1RA---_1RF0RG_1RA1RE_1RE0LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1919_11 : ~halts (TM_from_str "1RB1RF_1RC1RE_1LD0LA_1LE0LD_0RA0RG_0LB1RB_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1LE_1RD0RA_1RE0RD_0LA0LG_0RB1LB_---0RF") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1919_12 : ~halts (TM_from_str "1RB1RF_1RC1RE_1LD0RA_1LE0LD_0RA0RG_0LB1RB_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1LE_1RD0LA_1RE0RD_0LA0LG_0RB1LB_---0RF") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1919_13 : ~halts (TM_from_str "1RB1RF_1RC1RE_1LD1LB_1LE0LD_1RA1LG_0RD0RE_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1LE_1RD1RB_1RE0RD_1LA1RG_0LD0LE_---0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1919_14 : ~halts (TM_from_str "1RB1RF_1RC1RE_1LD1LD_1LE0LC_1RA0LD_0LF1RG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1LE_1RD1RD_1RE0RC_1LA0RD_0RF1LG_0LE---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1919_15 : ~halts (TM_from_str "1RB1RF_1RC1RE_1LD1LD_1LE0LC_1RA0LD_0RE1RG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1LE_1RD1RD_1RE0RC_1LA0RD_0LE1LG_0RA---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1919_16 : ~halts (TM_from_str "1RB1RF_1RC1RE_1RD0RB_1RE---_1LF0LG_1LA1LE_1LE0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1LE_1LD0LB_1LE---_1RF0RG_1RA1RE_1RE0LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1919_17 : ~halts (TM_from_str "1RB1RF_1RC1RE_1RD0RC_0LE1LA_1RA0LF_0RE0LG_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1LE_1LD0LC_0RE1RA_1LA0RF_0LE0RG_---1RD") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_1919_18 : ~halts (TM_from_str "1RB1RF_1RC1RF_0LD---_1LE0LD_1RA0RF_0RE0LG_0LG1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1LF_0RD---_1RE0RD_1LA0LF_0LE0RG_0RG1RD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_1919_19 : ~halts (TM_from_str "1RB1RF_1RC1RF_0LD---_1LE0LD_1RA0RF_0RE0LG_1LB1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1LF_0RD---_1RE0RD_1LA0LF_0LE0RG_1RB1RD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1919_20 : ~halts (TM_from_str "1RB1RF_1RC1RF_1LD0LC_0LE1LD_0RA0LC_1RG0LC_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1LF_1RD0RC_0RE1RD_0LA0RC_1LG0RC_0LE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1919_21 : ~halts (TM_from_str "1RB1RF_1RC1RF_1LD0LC_0LE1LD_0RA0LF_1RG0LC_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1LF_1RD0RC_0RE1RD_0LA0RF_1LG0RC_0LE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1919_22 : ~halts (TM_from_str "1RB1RF_1RC1RF_1LD0LC_0LE1LD_0RA1LA_1RG0LC_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1LF_1RD0RC_0RE1RD_0LA1RA_1LG0RC_0LE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1919_23 : ~halts (TM_from_str "1RB1RF_1RC1RF_1LD0LC_0LE1LD_0RA1LB_1RG0LC_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1LF_1RD0RC_0RE1RD_0LA1RB_1LG0RC_0LE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1919_24 : ~halts (TM_from_str "1RB1RF_1RC1RF_1LD1RC_1LE1LD_1RA0LE_1RG0RE_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1LF_1RD1LC_1RE1RD_1LA0RE_1LG0LE_0LE---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
