(* CTL7D_040.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 40) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_040_00 : ~halts (TM_from_str "1RB0LC_0RC1RA_0LD0RA_1LE1LF_1RF0LF_1LD0LG_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1LA_0RD0LA_1RE1RF_1LF0RF_1RD0RG_---1RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_040_01 : ~halts (TM_from_str "1RB0LC_0RC1RA_1LD0RA_0LE1LC_1LB0LF_1LG---_0LD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1LA_1RD0LA_0RE1RC_1RB0RF_1RG---_0RD0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_040_02 : ~halts (TM_from_str "1RB0LC_0RC1RB_0LD0LG_1RE0RA_1RF---_1LA1RD_0RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1LB_0RD0RG_1LE0LA_1LF---_1RA1LD_0LA0RC") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_040_03 : ~halts (TM_from_str "1RB0LC_0RC1RB_0LD0LG_1RE0RA_1RF---_1LA1RD_1RC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1LB_0RD0RG_1LE0LA_1LF---_1RA1LD_1LC0RC") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_040_04 : ~halts (TM_from_str "1RB0LC_0RC1RD_1LA1RG_1LE1RC_---0LF_0RA1LC_0RE1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1LD_1RA1LG_1RE1LC_---0RF_0LA1RC_0LE1LD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_040_05 : ~halts (TM_from_str "1RB0LC_0RC1RF_1RD1RB_1LE1RB_1RF1LE_0RG0LG_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1LF_1LD1LB_1RE1LB_1LF1RE_0LG0RG_---1RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_040_06 : ~halts (TM_from_str "1RB0LC_0RC1RG_1LD---_1LE1LD_1LA1LF_0RA1RG_0RF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1LG_1RD---_1RE1RD_1RA1RF_0LA1LG_0LF0RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_040_07 : ~halts (TM_from_str "1RB0LC_1LA---_0LD0LA_0LE1LD_1RF1LF_1RG0RA_0RE1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA---_0RD0RA_0RE1RD_1LF1RF_1LG0LA_0LE1LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_040_08 : ~halts (TM_from_str "1RB0LC_1LA---_1RD1LF_1RE0RG_1RD1RA_1RE1LC_0LA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA---_1LD1RF_1LE0LG_1LD1LA_1LE1RC_0RA1LG") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_040_09 : ~halts (TM_from_str "1RB0LC_1LA0RF_1RD1LG_0RE0LB_0LF1RC_1RA---_0RD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LF_1LD1RG_0LE0RB_0RF1LC_1LA---_0LD1RG") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_040_10 : ~halts (TM_from_str "1RB0LC_1LA0RG_0RD0LE_0RC---_1RF0LA_0RB0LG_1RA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LG_0LD0RE_0LC---_1LF0RA_0LB0RG_1LA1RE") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_040_11 : ~halts (TM_from_str "1RB0LC_1LA0RG_1LD1LC_0RE1RF_1RF1RF_1RB0LF_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LG_1RD1RC_0LE1LF_1LF1LF_1LB0RF_0LD---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_040_12 : ~halts (TM_from_str "1RB0LC_1LA0RG_1RD0LA_0RE0LG_1RE1RF_1RB---_1LF1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LG_1LD0RA_0LE0RG_1LE1LF_1LB---_1RF1RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_040_13 : ~halts (TM_from_str "1RB0LC_1LA0RG_1RD0LA_0RE1RB_1RE0RF_1LC---_1LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LG_1LD0RA_0LE1LB_1LE0LF_1RC---_1RA0RF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_040_14 : ~halts (TM_from_str "1RB0LC_1LA0RG_1RD1LF_0RE1RB_0LC1LC_---1LE_0LA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LG_1LD1RF_0LE1LB_0RC1RC_---1RE_0RA1LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_040_15 : ~halts (TM_from_str "1RB0LC_1LA1LB_0LD0LA_1RD0RE_1RB1RF_---1RG_1RG1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1RB_0RD0RA_1LD0LE_1LB1LF_---1LG_1LG1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_040_16 : ~halts (TM_from_str "1RB0LC_1LA1LC_0LD1RE_0RE1LG_1RF0RF_0RA0RD_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1RC_0RD1LE_0LE1RG_1LF0LF_0LA0LD_0RB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_040_17 : ~halts (TM_from_str "1RB0LC_1LA1LD_0LB0LF_1LA0RE_1RG1RF_0RA1RD_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1RD_0RB0RF_1RA0LE_1LG1LF_0LA1LD_0LF---") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_040_18 : ~halts (TM_from_str "1RB0LC_1LA1LD_0LB1LG_1LA0RE_1RG1RF_0RA1RD_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1RD_0RB1RG_1RA0LE_1LG1LF_0LA1LD_0LF---") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_040_19 : ~halts (TM_from_str "1RB0LC_1LA1LD_0LB1RD_1LA0RE_1RG1RF_0RA1RD_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1RD_0RB1LD_1RA0LE_1LG1LF_0LA1LD_0LF---") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_040_20 : ~halts (TM_from_str "1RB0LC_1LA1RB_1LD0RF_0RE0LB_0RA1RE_1RC0RG_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LB_1RD0LF_0LE0RB_0LA1LE_1LC0LG_1RD---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_040_21 : ~halts (TM_from_str "1RB0LC_1LA1RB_1LD0RF_0RE0LB_0RA1RE_1RC0RG_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LB_1RD0LF_0LE0RB_0LA1LE_1LC0LG_1LE---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_040_22 : ~halts (TM_from_str "1RB0LC_1LA1RC_0RD0LE_1LE1RG_1LF0RC_1LA1RF_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LC_0LD0RE_1RE1LG_1RF0LC_1RA1LF_---0LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_040_23 : ~halts (TM_from_str "1RB0LC_1LA1RC_1RD0LA_0RE---_1RG0RF_1LF1LE_1RE1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LC_1LD0RA_0LE---_1LG0LF_1RF1RE_1LE1LB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_040_24 : ~halts (TM_from_str "1RB0LC_1LA1RD_0RD1LD_1LE1RF_1LB0LD_0RG1RB_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LD_0LD1RD_1RE1LF_1RB0RD_0LG1LB_---1LC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
