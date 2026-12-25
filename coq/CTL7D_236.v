(* CTL7D_236.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 236) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_236_00 : ~halts (TM_from_str "1RB0LA_1RC1LB_0LD0RF_0RG0LE_1RE1RF_1LA0RD_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1RB_0RD0LF_0LG0RE_1LE1LF_1RA0LD_1RF---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_236_01 : ~halts (TM_from_str "1RB0LA_1RC1LB_0LD0RF_1RG0LE_1RE1RF_1LA0RD_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1RB_0RD0LF_1LG0RE_1LE1LF_1RA0LD_0RB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_236_02 : ~halts (TM_from_str "1RB0LA_1RC1LC_1LD0RA_1LE1RD_---1LF_1RA0LG_1LB1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1RC_1RD0LA_1RE1LD_---1RF_1LA0RG_1RB1LD") (CPS_LRU_FAR 20000 10000 2 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_236_03 : ~halts (TM_from_str "1RB0LA_1RC1LC_1LD0RG_---0LE_1RF1LE_0RA1LD_0RD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1RC_1RD0LG_---0RE_1LF1RE_0LA1RD_0LD1RG") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_236_04 : ~halts (TM_from_str "1RB0LA_1RC1LE_0RD0RE_1LE0RG_0LF1RC_1RA1LA_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1RE_0LD0LE_1RE0LG_0RF1LC_1LA1RA_0LA---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_236_05 : ~halts (TM_from_str "1RB0LA_1RC1LF_0LD0RD_1LE1RD_---1LA_1RA0RG_0RF1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1RF_0RD0LD_1RE1LD_---1RA_1LA0LG_0LF1LF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_236_06 : ~halts (TM_from_str "1RB0LA_1RC1LF_1LD0RA_---0LE_0LG0LF_0LB1RC_0RA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1RF_1RD0LA_---0RE_0RG0RF_0RB1LC_0LA1RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_236_07 : ~halts (TM_from_str "1RB0LA_1RC1LF_1LD1RF_0LA0LE_1RD1LD_0LB1RG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1RF_1RD1LF_0RA0RE_1LD1RD_0RB1LG_---0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_236_08 : ~halts (TM_from_str "1RB0LA_1RC1LG_1RD0RC_1LE0LB_0LF1LE_0LA---_1LG1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1RG_1LD0LC_1RE0RB_0RF1RE_0RA---_1RG1RA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_236_09 : ~halts (TM_from_str "1RB0LA_1RC1RA_1LD---_0LE0LD_0LF1LE_1RF0RG_1RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LA_1RD---_0RE0RD_0RF1RE_1LF0LG_1LA1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_236_10 : ~halts (TM_from_str "1RB0LA_1RC1RA_1LD---_0LE0LD_0RF1LE_1RF0RG_1RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LA_1RD---_0RE0RD_0LF1RE_1LF0LG_1LA1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_236_11 : ~halts (TM_from_str "1RB0LA_1RC1RA_1LD0RG_0RA0LE_1LB0LF_1RC0LC_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LA_1RD0LG_0LA0RE_1RB0RF_1LC0RC_0LB---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_236_12 : ~halts (TM_from_str "1RB0LA_1RC1RA_1RD0RC_0RE0LE_0LF0RE_1LG---_1LF1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LA_1LD0LC_0LE0RE_0RF0LE_1RG---_1RF1RA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_236_13 : ~halts (TM_from_str "1RB0LA_1RC1RA_1RD1RG_0LE0LE_0LF1LE_0RB1LF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LA_1LD1LG_0RE0RE_0RF1RE_0LB1RF_---0LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_236_14 : ~halts (TM_from_str "1RB0LA_1RC1RC_0RD1RA_0RE0RG_1LE1LF_1RC1LF_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LC_0LD1LA_0LE0LG_1RE1RF_1LC1RF_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_236_15 : ~halts (TM_from_str "1RB0LA_1RC1RC_0RD1RA_0RE0RG_1LE1LF_1RC1LF_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LC_0LD1LA_0LE0LG_1RE1RF_1LC1RF_---1LC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_236_16 : ~halts (TM_from_str "1RB0LA_1RC1RE_1LD1RD_1LG0LE_0RF1RA_1RC---_1LC0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LE_1RD1LD_1RG0RE_0LF1LA_1LC---_1RC0LG") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_236_17 : ~halts (TM_from_str "1RB0LA_1RC1RF_0LD0RE_0RA1LA_1RA---_1RG1RB_1RD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LF_0RD0LE_0LA1RA_1LA---_1LG1LB_1LD1RG") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_236_18 : ~halts (TM_from_str "1RB0LA_1RC1RF_1LD1RE_1RB0LC_0RF---_0RB0LG_1LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LF_1RD1LE_1LB0RC_0LF---_0LB0RG_1RA0RF") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_236_19 : ~halts (TM_from_str "1RB0LA_1RC1RF_1RD---_1LE0RF_0LB1LE_0LA0RG_0LD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LF_1LD---_1RE0LF_0RB1RE_0RA0LG_0RD1LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_236_20 : ~halts (TM_from_str "1RB0LA_1RC1RF_1RD0RC_0RE0LG_0LF0RG_1LF1LA_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LF_1LD0LC_0LE0RG_0RF0LG_1RF1RA_---0LE") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_236_21 : ~halts (TM_from_str "1RB0LA_1RC1RF_1RD0RF_1LE---_0LA1LE_0LA0RG_0LD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LF_1LD0LF_1RE---_0RA1RE_0RA0LG_0RD1LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_236_22 : ~halts (TM_from_str "1RB0LA_1RC1RG_0LD1LA_1LF0RE_1LC0RA_1RE1RG_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LG_0RD1RA_1RF0LE_1RC0LA_1LE1LG_---0LD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_236_23 : ~halts (TM_from_str "1RB0LA_1RC1RG_0RD0LB_0LE0LD_1LF1LD_0LG1LA_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LG_0LD0RB_0RE0RD_1RF1RD_0RG1RA_0LA---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_236_24 : ~halts (TM_from_str "1RB0LA_1RC1RG_0RD0LB_0LE0LD_1LF1LD_0RF1LA_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LG_0LD0RB_0RE0RD_1RF1RD_0LF1RA_0LA---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
