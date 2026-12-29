(* CTL7D_6770.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6770) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6770_00 : ~halts (TM_from_str "1RB0LD_1RC0LA_1LA0RG_0RC1LE_0LF0LE_1RB---_1LD1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0RA_1RA0LG_0LC1RE_0RF0RE_1LB---_1RD1LC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6770_01 : ~halts (TM_from_str "1RB0LD_1RC0LF_1LA1RC_0LG0LE_0LF0LB_1RF0RA_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0RF_1RA1LC_0RG0RE_0RF0RB_1LF0LA_---1RD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6770_02 : ~halts (TM_from_str "1RB0LD_1RC0LG_1LA1RC_0LD0LE_0LF0LB_1RF0RA_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0RG_1RA1LC_0RD0RE_0RF0RB_1LF0LA_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6770_03 : ~halts (TM_from_str "1RB0LD_1RC0RA_0RD0RB_1LE0RF_1LB0LE_1LA0RG_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LA_0LD0LB_1RE0LF_1RB0RE_1RA0LG_0LF---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6770_04 : ~halts (TM_from_str "1RB0LD_1RC0RA_1LA0RF_1LE1LE_0RF0LF_0RB1LG_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LA_1RA0LF_1RE1RE_0LF0RF_0LB1RG_1RC---") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6770_05 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA0RG_1RF1LE_1LD---_1LA1LC_0RB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LB_1RA0LG_1LF1RE_1RD---_1RA1RC_0LB0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6770_06 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA1RC_0LG1LE_0LF1LD_1RA1RF_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LB_1RA1LC_0RG1RE_0RF1RD_1LA1LF_0RA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6770_07 : ~halts (TM_from_str "1RB0LD_1RC0RC_1LA1RF_0RE0LE_1RC1LC_0RA0RG_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LC_1RA1LF_0LE0RE_1LC1RC_0LA0LG_1RF---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6770_08 : ~halts (TM_from_str "1RB0LD_1RC0RC_1LA1RG_0RF0LE_1RC1LC_1RC---_0RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LC_1RA1LG_0LF0RE_1LC1RC_1LC---_0LA0LF") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6770_09 : ~halts (TM_from_str "1RB0LD_1RC0RG_1RD1RF_1LE0LE_1RB1LF_0RD0RA_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LG_1LD1LF_1RE0RE_1LB1RF_0LD0LA_0LE---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6770_10 : ~halts (TM_from_str "1RB0LD_1RC1LB_1RD0RE_1LA0LA_1RB1RF_0RE1RG_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1RB_1LD0LE_1RA0RA_1LB1LF_0LE1LG_1LB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6770_11 : ~halts (TM_from_str "1RB0LD_1RC1LE_1RD0RB_1LA0RC_0LF0LA_---1LG_0LG1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1RE_1LD0LB_1RA0LC_0RF0RA_---1RG_0RG1RD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6770_12 : ~halts (TM_from_str "1RB0LD_1RC1LF_1LA0RB_1LC1LE_0RA0RF_0LG1RF_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1RF_1RA0LB_1RC1RE_0LA0LF_0RG1LF_---0LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6770_13 : ~halts (TM_from_str "1RB0LD_1RC1RA_0RD1RG_1RE1LF_1RF---_1LA1LB_0RA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LA_0LD1LG_1LE1RF_1LF---_1RA1RB_0LA0LA") (RWL_mod_FAR 40000 20000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6770_14 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LD0LG_1LA0LA_0RA1RF_0RG---_0RD0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LE_1RD0RG_1RA0RA_0LA1LF_0LG---_0LD0LD") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6770_15 : ~halts (TM_from_str "1RB0LD_1RC1RF_0RD0RG_0RE0LA_1LE1LF_0RD0LA_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LF_0LD0LG_0LE0RA_1RE1RF_0LD0RA_---1LB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6770_16 : ~halts (TM_from_str "1RB0LE_0LC0RC_0RE1RD_1LA---_1RF0LG_0LG1RC_1LA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC0LC_0LE1LD_1RA---_1LF0RG_0RG1LC_1RA1RF") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6770_17 : ~halts (TM_from_str "1RB0LE_0LC0RF_1RD0LB_1LA0LE_0RD1LC_0RF1RG_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC0LF_1LD0RB_1RA0RE_0LD1RC_0LF1LG_0LB---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6770_18 : ~halts (TM_from_str "1RB0LE_0LC1LA_1RC0RD_1LB1RD_1LF0LC_0LB1LG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC1RA_1LC0LD_1RB1LD_1RF0RC_0RB1RG_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6770_19 : ~halts (TM_from_str "1RB0LE_0LC1LA_1RC0RD_1LB1RD_1LF0LC_0RE0LG_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC1RA_1LC0LD_1RB1LD_1RF0RC_0LE0RG_---1RF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6770_20 : ~halts (TM_from_str "1RB0LE_0LC1LE_0RD1LC_1RB1LB_0RF1RE_1RG1RA_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC1RE_0LD1RC_1LB1RB_0LF1LE_1LG1LA_0LB---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6770_21 : ~halts (TM_from_str "1RB0LE_0LC1LE_0RD1LC_1RE1LB_0RF1RE_1RG1RA_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC1RE_0LD1RC_1LE1RB_0LF1LE_1LG1LA_0LA---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6770_22 : ~halts (TM_from_str "1RB0LE_0LC1LG_1LD1LC_1RE0LB_0RF1RE_1RA1RA_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC1RG_1RD1RC_1LE0RB_0LF1LE_1LA1LA_---0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6770_23 : ~halts (TM_from_str "1RB0LE_0LC1LG_1LD1LC_1RE0LB_0RF1RE_1RA1RA_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC1RG_1RD1RC_1LE0RB_0LF1LE_1LA1LA_---1RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6770_24 : ~halts (TM_from_str "1RB0LE_0LC1RB_1RD0RC_1RE1RE_1LF0LG_1LA1LF_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC1LB_1LD0LC_1LE1LE_1RF0RG_1RA1RF_---1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
