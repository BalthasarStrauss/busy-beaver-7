(* CTL7D_1473.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1473) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1473_00 : ~halts (TM_from_str "1RB1RC_1LA0RA_1RF1LD_---0LE_0RB0LC_1LG0RA_1RC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA0LA_1LF1RD_---0RE_0LB0RC_1RG0LA_1LC1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1473_01 : ~halts (TM_from_str "1RB1RC_1LA0RA_1RF1LD_---0LE_1RC0LC_1LG1LB_0LE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA0LA_1LF1RD_---0RE_1LC0RC_1RG1RB_0RE1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1473_02 : ~halts (TM_from_str "1RB1RC_1LA0RC_1LD0RB_0LE0LG_1LD1LF_1LA1LB_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA0LC_1RD0LB_0RE0RG_1RD1RF_1RA1RB_0RF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1473_03 : ~halts (TM_from_str "1RB1RC_1LA0RC_1LD0RB_0LE0LG_1LD1LF_1LA1LF_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA0LC_1RD0LB_0RE0RG_1RD1RF_1RA1RF_0RF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1473_04 : ~halts (TM_from_str "1RB1RC_1LA0RC_1LE0RD_0RC1RB_1LF1LG_0LA0LD_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA0LC_1RE0LD_0LC1LB_1RF1RG_0RA0RD_0RE---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1473_05 : ~halts (TM_from_str "1RB1RC_1LA0RD_0RG0RD_1LE1RA_1LF1LA_1RA0LE_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA0LD_0LG0LD_1RE1LA_1RF1RA_1LA0RE_---1RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1473_06 : ~halts (TM_from_str "1RB1RC_1LA0RD_0RG0RD_1LE1RA_1LF1LA_1RG0LE_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA0LD_0LG0LD_1RE1LA_1RF1RA_1LG0RE_---1RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1473_07 : ~halts (TM_from_str "1RB1RC_1LA0RE_0RG0LD_1RF1LE_1LD0LD_0RA1RB_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA0LE_0LG0RD_1LF1RE_1RD0RD_0LA1LB_---1LF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1473_08 : ~halts (TM_from_str "1RB1RC_1LA0RE_1LD1LC_0LB0LF_1RB1LE_1LE0LG_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA0LE_1RD1RC_0RB0RF_1LB1RE_1RE0RG_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1473_09 : ~halts (TM_from_str "1RB1RC_1LA0RE_1RE1LD_0RF0LC_1RA1LF_---0LG_1LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA0LE_1LE1RD_0LF0RC_1LA1RF_---0RG_1RA0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1473_10 : ~halts (TM_from_str "1RB1RC_1LA0RE_1RF1LD_---0LE_1RC0LC_1LG0LB_0LE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA0LE_1LF1RD_---0RE_1LC0RC_1RG0RB_0RE1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1473_11 : ~halts (TM_from_str "1RB1RC_1LA0RE_1RG1LD_0LE0LE_1RA1LF_0LE1LC_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA0LE_1LG1RD_0RE0RE_1LA1RF_0RE1RC_---0LB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1473_12 : ~halts (TM_from_str "1RB1RC_1LA0RF_---1LD_1LA0LE_1LD1LA_1RG0RA_1LA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA0LF_---1RD_1RA0RE_1RD1RA_1LG0LA_1RA0LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_1473_13 : ~halts (TM_from_str "1RB1RC_1LA0RF_0RD1LD_0LG0LE_1LB---_1LG0RA_1LC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA0LF_0LD1RD_0RG0RE_1RB---_1RG0LA_1RC0RD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1473_14 : ~halts (TM_from_str "1RB1RC_1LA0RF_0RE1LD_1RF0LC_0LD1LE_1RA0LG_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA0LF_0LE1RD_1LF0RC_0RD1RE_1LA0RG_---1RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1473_15 : ~halts (TM_from_str "1RB1RC_1LA0RF_1LD1LC_0LE0LE_1LF0LG_1RB1LF_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA0LF_1RD1RC_0RE0RE_1RF0RG_1LB1RF_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1473_16 : ~halts (TM_from_str "1RB1RC_1LA0RF_1LD1LC_0RE0LD_0LB1RE_1RB1RG_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA0LF_1RD1RC_0LE0RD_0RB1LE_1LB1LG_---0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1473_17 : ~halts (TM_from_str "1RB1RC_1LA0RF_1LE0LD_1RA1LC_0RC1LB_1RC1RG_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA0LF_1RE0RD_1LA1RC_0LC1RB_1LC1LG_---1LA") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1473_18 : ~halts (TM_from_str "1RB1RC_1LA0RF_1RA0LD_1LC1LE_0LB0LC_1RD1RG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA0LF_1LA0RD_1RC1RE_0RB0RC_1LD1LG_0RA---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1473_19 : ~halts (TM_from_str "1RB1RC_1LA0RF_1RF0LD_1LA1RE_1LE0LC_1RA1LG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA0LF_1LF0RD_1RA1LE_1RE0RC_1LA1RG_---0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1473_20 : ~halts (TM_from_str "1RB1RC_1LA0RF_1RF0LD_1LE1RD_1RB0LC_1RA1LG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA0LF_1LF0RD_1RE1LD_1LB0RC_1LA1RG_---0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1473_21 : ~halts (TM_from_str "1RB1RC_1LA0RF_1RG1LD_---0RE_0LF1LE_1RC0LC_1LE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA0LF_1LG1RD_---0LE_0RF1RE_1LC0RC_1RE0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1473_22 : ~halts (TM_from_str "1RB1RC_1LA0RG_---1RD_1LE0LF_0RB1LD_1LD0LF_1RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA0LG_---1LD_1RE0RF_0LB1RD_1RD0RF_1LA1LE") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1473_23 : ~halts (TM_from_str "1RB1RC_1LA0RG_0LE1LD_0LC0LE_0RF0LC_1RE0RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA0LG_0RE1RD_0RC0RE_0LF0RC_1LE0LG_1LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1473_24 : ~halts (TM_from_str "1RB1RC_1LA0RG_0RA1LD_0LF1RE_0LE0RD_0LC1LF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA0LG_0LA1RD_0RF1LE_0RE0LD_0RC1RF_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
