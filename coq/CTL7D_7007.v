(* CTL7D_7007.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 7007) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7007_00 : ~halts (TM_from_str "1RB0LC_0RC0LF_0LD0RD_1LE0LG_1RB1LC_1RA0RF_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0RF_0RD0LD_1RE0RG_1LB1RC_1LA0LF_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_7007_01 : ~halts (TM_from_str "1RB0LC_1RC---_0LD1LE_0RA1LD_0RF1RE_1RG1RG_1RD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC---_0RD1RE_0LA1RD_0LF1LE_1LG1LG_1LD1LA") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7007_02 : ~halts (TM_from_str "1RB0LD_0RC0LC_0LD0RD_0RE1LE_0LF1RA_1LD1LG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0RC_0RD0LD_0LE1RE_0RF1LA_1RD1RG_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_7007_03 : ~halts (TM_from_str "1RB0LE_0LC1RC_1LD0RC_1LA1LE_1LD0LF_0LG---_1RE0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC1LC_1RD0LC_1RA1RE_1RD0RF_0RG---_1LE0LG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7007_04 : ~halts (TM_from_str "1RB0LE_0RC0RC_1RD0RG_1RE1LB_1LA1RF_0LA---_1RC1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LC_1LD0LG_1LE1RB_1RA1LF_0RA---_1LC1LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7007_05 : ~halts (TM_from_str "1RB0LE_0RC1LF_0LD0RD_1LE1LG_0RF1LC_0LG0RF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1RF_0RD0LD_1RE1RG_0LF1RC_0RG0LF_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7007_06 : ~halts (TM_from_str "1RB0LE_1LB0LC_1RD0RE_1RA0RF_1LC1RD_---0RG_0RB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RB0RC_1LD0LE_1LA0LF_1RC1LD_---0LG_0LB0RB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_7007_07 : ~halts (TM_from_str "1RB0LE_1LC0RD_1LA0LC_0RD1RC_1LF---_0RA0LG_0LF0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LD_1RA0RC_0LD1LC_1RF---_0LA0RG_0RF0RG") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7007_08 : ~halts (TM_from_str "1RB0LE_1LC1RB_0RD0RD_1LE1RC_1LF0LG_1LA1LF_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LB_0LD0LD_1RE1LC_1RF0RG_1RA1RF_---0LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7007_09 : ~halts (TM_from_str "1RB0LE_1LC1RB_1RE0RD_1LE1RC_1LF0LG_1LA1LF_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LB_1LE0LD_1RE1LC_1RF0RG_1RA1RF_---1RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_7007_10 : ~halts (TM_from_str "1RB0LE_1RC0RE_1LD1RF_1RA1LD_0RG0LD_0RD0RB_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LE_1RD1LF_1LA1RD_0LG0RD_0LD0LB_0RD---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_7007_11 : ~halts (TM_from_str "1RB0LF_0LB1RC_0RD0RB_1LE1RD_0LA1LC_0RG0LG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RB1LC_0LD0LB_1RE1LD_0RA1RC_0LG0RG_0RC---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_7007_12 : ~halts (TM_from_str "1RB0LF_0LC1RD_1LE0RD_1LC0RC_1LA1LF_1RB0LG_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC1LD_1RE0LD_1RC0LC_1RA1RF_1LB0RG_1RD---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7007_13 : ~halts (TM_from_str "1RB0LF_0LC1RF_0LD1LC_0RE0RB_1RB0RG_1RA0RD_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC1LF_0RD1RC_0LE0LB_1LB0LG_1LA0LD_---1RE") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7007_14 : ~halts (TM_from_str "1RB0LF_0RC0LC_0LD0RE_1LE0LG_1RA1LF_0RD0RE_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0RC_0RD0LE_1RE0RG_1LA1RF_0LD0LE_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7007_15 : ~halts (TM_from_str "1RB0LF_0RC0LE_1RD0LE_1LE1LG_1RG1LA_0LA---_0RG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0RE_1LD0RE_1RE1RG_1LG1RA_0RA---_0LG0LB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7007_16 : ~halts (TM_from_str "1RB0LF_1LB0RC_1RE0RD_1RC1RD_1RF1LB_1LA1RG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RB0LC_1LE0LD_1LC1LD_1LF1RB_1RA1LG_0RA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7007_17 : ~halts (TM_from_str "1RB0LF_1LC0RD_1RF1LA_0RD1RE_0RB---_0LA1LG_1RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LD_1LF1RA_0LD1LE_0LB---_0RA1RG_1LA0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7007_18 : ~halts (TM_from_str "1RB0LF_1LC1RB_---0RD_1RE1RE_1RF1RF_1LG0LC_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LB_---0LD_1LE1LE_1LF1LF_1RG0RC_1RA1RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7007_19 : ~halts (TM_from_str "1RB0LF_1RC0LA_0RD1RC_0RE1LA_1LE1LB_1RG1LF_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0RA_0LD1LC_0LE1RA_1RE1RB_1LG1RF_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7007_20 : ~halts (TM_from_str "1RB0LG_1LB1LC_1RD---_1LF1RE_1LE0RD_0LA0LF_0LG1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RB1RC_1LD---_1RF1LE_1RE0LD_0RA0RF_0RG1RF") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7007_21 : ~halts (TM_from_str "1RB0LG_1LC0LE_0RC1RD_0RF1LB_1RC1LA_0LA0LC_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0RE_0LC1LD_0LF1RB_1LC1RA_0RA0RC_0RA---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7007_22 : ~halts (TM_from_str "1RB0LG_1RC0RE_1LD0LA_1LA0LD_1LF1RD_0RB0LF_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LE_1RD0RA_1RA0RD_1RF1LD_0LB0RF_1LE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7007_23 : ~halts (TM_from_str "1RB0LG_1RC1RA_0RD1LB_0LE0RF_1LF1LC_1RG1LD_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LA_0LD1RB_0RE0LF_1RF1RC_1LG1RD_---0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7007_24 : ~halts (TM_from_str "1RB0RB_1RC0LF_1LD0RG_---0LE_1LA1RC_0LA1RG_1RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC0RF_1RD0LG_---0RE_1RA1LC_0RA1LG_1LA0LD") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
