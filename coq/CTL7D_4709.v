(* CTL7D_4709.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4709) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4709_00 : ~halts (TM_from_str "1RB0RF_0RC1RA_1LD0RG_1LE0LF_0RA1LD_1RA0LD_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC1LA_1RD0LG_1RE0RF_0LA1RD_1LA0RD_---1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4709_01 : ~halts (TM_from_str "1RB0RF_0RC1RC_1LD0RB_0LD1LE_1LF1LG_0LA1RD_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC1LC_1RD0LB_0RD1RE_1RF1RG_0RA1LD_1RA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4709_02 : ~halts (TM_from_str "1RB0RF_1LC1RE_0LF1LD_0RE0LC_1LF1RB_1LG0RF_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LE_0RF1RD_0LE0RC_1RF1LB_1RG0LF_0RA---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4709_03 : ~halts (TM_from_str "1RB0RF_1RC0RA_1LD0RA_0LA0LE_1RD1LD_0LD1RG_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LA_1RD0LA_0RA0RE_1LD1RD_0RD1LG_1LD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4709_04 : ~halts (TM_from_str "1RB0RG_1LC0RG_---1LD_0LE0LB_1LF0LA_1LG0RD_1RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LG_---1RD_0RE0RB_1RF0RA_1RG0LD_1LA0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4709_05 : ~halts (TM_from_str "1RB0RG_1RC0LF_1RD0LG_1RE1RA_0RF---_1LF1LG_1RC1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RF_1LD0RG_1LE1LA_0LF---_1RF1RG_1LC1RC") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4709_06 : ~halts (TM_from_str "1RB1LA_0LA1RC_1RD1RE_1RA1RG_0RA0LF_0RC1LF_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RA1LC_1LD1LE_1LA1LG_0LA0RF_0LC1RF_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4709_07 : ~halts (TM_from_str "1RB1LB_0RC0LA_1RD1RE_1LB---_0RF1RC_1LF1LG_1LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0RA_1LD1LE_1RB---_0LF1LC_1RF1RG_1RA0RB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4709_08 : ~halts (TM_from_str "1RB1LB_1LC0LA_1RE0RD_1LA1RE_0RF1RD_0LD0RG_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0RA_1LE0LD_1RA1LE_0LF1LD_0RD0LG_1LB---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4709_09 : ~halts (TM_from_str "1RB1LB_1LC1LA_1LD0LB_1RD0RE_1RG1RF_1RB1RD_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC1RA_1RD0RB_1LD0LE_1LG1LF_1LB1LD_0RB---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4709_10 : ~halts (TM_from_str "1RB1LB_1RC1RE_1LD---_0LG0RE_1RA0LF_1RD1LF_1RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC1LE_1RD---_0RG0LE_1LA0RF_1LD1RF_1LA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4709_11 : ~halts (TM_from_str "1RB1LC_0RC---_1RD1LA_1LE0RD_1RG0LF_0RE0LE_1RC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC---_1LD1RA_1RE0LD_1LG0RF_0LE0RE_1LC1LG") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4709_12 : ~halts (TM_from_str "1RB1LC_1LA0RE_0RD---_1LF0LB_1RE1RD_1LG0LF_0LG1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LE_0LD---_1RF0RB_1LE1LD_1RG0RF_0RG1RB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4709_13 : ~halts (TM_from_str "1RB1LD_0RC1RE_1RD1RG_1LA0LA_0RF1RB_1LC---_0LD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LE_1LD1LG_1RA0RA_0LF1LB_1RC---_0RD0LC") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4709_14 : ~halts (TM_from_str "1RB1LE_0RC1RB_1LD0RB_1LA0RA_0LC0LF_0LG0LA_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LB_1RD0LB_1RA0LA_0RC0RF_0RG0RA_0LE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4709_15 : ~halts (TM_from_str "1RB1LE_1LC0RD_1RD1LC_1RB1LA_0RB0LF_1LG0LA_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LD_1LD1RC_1LB1RA_0LB0RF_1RG0RA_---0RB") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4709_16 : ~halts (TM_from_str "1RB1LF_0RC0RF_0LD---_1RE1LD_0LF0RB_1RD0LG_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0LF_0RD---_1LE1RD_0RF0LB_1LD0RG_1RA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4709_17 : ~halts (TM_from_str "1RB1LG_0RC---_1RD0RE_1RE1RA_1LF1RC_1LG0LF_0RC1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC---_1LD0LE_1LE1LA_1RF1LC_1RG0RF_0LC1RD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4709_18 : ~halts (TM_from_str "1RB1LG_0RC1LA_1LD1RE_0LD1RC_0RB0RF_1RE---_0RB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1RA_1RD1LE_0RD1LC_0LB0LF_1LE---_0LB0LG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4709_19 : ~halts (TM_from_str "1RB1LG_1LC1RB_1LE0RD_0RF1RC_1LA0LC_0RE1LB_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LB_1RE0LD_0LF1LC_1RA0RC_0LE1RB_1LC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4709_20 : ~halts (TM_from_str "1RB1RA_1LC1RF_0LD0LC_1RE1LD_0RF1RE_1RA1LG_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LF_0RD0RC_1LE1RD_0LF1LE_1LA1RG_---0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4709_21 : ~halts (TM_from_str "1RB1RA_1RC0RB_1RD0LE_1LE1RG_1LE1LF_1LE0LA_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LB_1LD0RE_1RE1LG_1RE1RF_1RE0RA_0RC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4709_22 : ~halts (TM_from_str "1RB1RC_1LC0RB_1LD1RA_0RC1LE_0LF0LD_1RB0LG_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LB_1RD1LA_0LC1RE_0RF0RD_1LB0RG_---1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4709_23 : ~halts (TM_from_str "1RB1RC_1LC0RB_1LD1RA_0RC1LE_1LF0LD_1RA0LG_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LB_1RD1LA_0LC1RE_1RF0RD_1LA0RG_---1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4709_24 : ~halts (TM_from_str "1RB1RC_1LC0RE_1RA0RD_0LG0LE_1LF1LC_0RA0LD_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LE_1LA0LD_0RG0RE_1RF1RC_0LA0RD_0RB---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
