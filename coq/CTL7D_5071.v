(* CTL7D_5071.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5071) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5071_00 : ~halts (TM_from_str "1RB0RG_1RC0LF_1LD0LE_1RF0LC_0LB0RE_0RA0RD_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RF_1RD0RE_1LF0RC_0RB0LE_0LA0LD_0LE---") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5071_01 : ~halts (TM_from_str "1RB0RG_1RC0RF_1LD0RD_---0LE_0LF1RC_1RG0LF_1RA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LF_1RD0LD_---0RE_0RF1LC_1LG0RF_1LA1RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5071_02 : ~halts (TM_from_str "1RB0RG_1RC1LC_1LD0LG_1LG1RE_---1RF_1LB0RA_1RD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1RC_1RD0RG_1RG1LE_---1LF_1RB0LA_1LD0RB") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5071_03 : ~halts (TM_from_str "1RB0RG_1RC1LC_1LD0RE_1RA0LE_0RF0LD_0LC0LC_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1RC_1RD0LE_1LA0RE_0LF0RD_0RC0RC_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5071_04 : ~halts (TM_from_str "1RB0RG_1RC1LE_0LD1RA_1RE0LE_1LB1RF_0RD0LD_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1RE_0RD1LA_1LE0RE_1RB1LF_0LD0RD_---1RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5071_05 : ~halts (TM_from_str "1RB0RG_1RC1RA_1LD1LE_0LF0LC_1LC0RC_1LA---_0RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LA_1RD1RE_0RF0RC_1RC0LC_1RA---_0LA1LB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5071_06 : ~halts (TM_from_str "1RB0RG_1RC1RA_1LD1LE_0LF0LC_1LC1LC_1LA---_0RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LA_1RD1RE_0RF0RC_1RC1RC_1RA---_0LA0RG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5071_07 : ~halts (TM_from_str "1RB0RG_1RC1RA_1LD1LE_0LF0LC_1LC1LC_1LA---_0RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LA_1RD1RE_0RF0RC_1RC1RC_1RA---_0LA1LB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5071_08 : ~halts (TM_from_str "1RB0RG_1RC1RA_1LD1LE_0LF0LC_1RC1LC_1LA---_0RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LA_1RD1RE_0RF0RC_1LC1RC_1RA---_0LA0RG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5071_09 : ~halts (TM_from_str "1RB0RG_1RC1RE_0RD1RC_1LE1RA_0LF---_1LG1LF_1LB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LE_0LD1LC_1RE1LA_0RF---_1RG1RF_1RB0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5071_10 : ~halts (TM_from_str "1RB1LA_0LB1RC_1LD1RF_1RC1LE_1LD0LD_0RG0RA_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RB1LC_1RD1LF_1LC1RE_1RD0RD_0LG0LA_---1LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5071_11 : ~halts (TM_from_str "1RB1LA_0LC0RA_1LF0RD_1LE0LG_1LC1LA_1RG0LD_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RC0LA_1RF0LD_1RE0RG_1RC1RA_1LG0RD_---0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5071_12 : ~halts (TM_from_str "1RB1LA_0LC0RB_0RA1LD_1LE0LG_0LF0LA_1RA0LA_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RC0LB_0LA1RD_1RE0RG_0RF0RA_1LA0RA_1RE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5071_13 : ~halts (TM_from_str "1RB1LA_0LC0RC_0RF1LD_1LE1RE_1LC0LA_---0RG_0LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RC0LC_0LF1RD_1RE1LE_1RC0RA_---0LG_0RD1LG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5071_14 : ~halts (TM_from_str "1RB1LA_0LC1RF_---1RD_1LE0LE_1RF1LD_0LC1RG_0RF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RC1LF_---1LD_1RE0RE_1LF1RD_0RC1LG_0LF0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5071_15 : ~halts (TM_from_str "1RB1LA_0LC1RF_0LD1LC_0LE0LC_1LA1RA_0RG0RE_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RC1LF_0RD1RC_0RE0RC_1RA1LA_0LG0LE_0LA---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5071_16 : ~halts (TM_from_str "1RB1LA_0LC1RG_0LD1LC_0LE0LC_1LF1RA_0RA---_0RF0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RC1LG_0RD1RC_0RE0RC_1RF1LA_0LA---_0LF0LE") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5071_17 : ~halts (TM_from_str "1RB1LA_0RC0LD_1RD0RG_0RE0LB_1LF0RA_1RA---_0RE1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0RD_1LD0LG_0LE0RB_1RF0LA_1LA---_0LE1LF") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5071_18 : ~halts (TM_from_str "1RB1LA_0RC0LE_1RD0LA_1RE0RB_0LF0RG_0LA1LF_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0RE_1LD0RA_1LE0LB_0RF0LG_0RA1RF_1RE---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5071_19 : ~halts (TM_from_str "1RB1LA_0RC0LF_1RD0LA_0LE1RG_1RA1LE_1LB1LF_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0RF_1LD0RA_0RE1LG_1LA1RE_1RB1RF_---1LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5071_20 : ~halts (TM_from_str "1RB1LA_0RC0LF_1RD0LA_1RE0RF_1LF1RG_0LA1LF_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0RF_1LD0RA_1LE0LF_1RF1LG_0RA1RF_---1LC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5071_21 : ~halts (TM_from_str "1RB1LA_0RC0LF_1RD0LA_1RE0RG_0LF1RC_0LA1LF_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0RF_1LD0RA_1LE0LG_0RF1LC_0RA1RF_---1RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5071_22 : ~halts (TM_from_str "1RB1LA_0RC0LF_1RD0LA_1RE1RG_1LF1RG_0LA1LF_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0RF_1LD0RA_1LE1LG_1RF1LG_0RA1RF_---1LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5071_23 : ~halts (TM_from_str "1RB1LA_0RC0RA_1LD0LA_1LE0LF_1RB0LD_1LG1RD_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0LA_1RD0RA_1RE0RF_1LB0RD_1RG1LD_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5071_24 : ~halts (TM_from_str "1RB1LA_0RC0RG_1RD0RE_1LE1LA_1RF0LD_---1RB_1LD0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0LG_1LD0LE_1RE1RA_1LF0RD_---1LB_1RD0LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
