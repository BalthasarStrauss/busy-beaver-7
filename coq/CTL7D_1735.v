(* CTL7D_1735.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1735) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1735_00 : ~halts (TM_from_str "1RB1RE_1RC0RC_1LD1RA_0LF1LB_0RC---_0LG1RF_0RG0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0LC_1RD1LA_0RF1RB_0LC---_0RG1LF_0LG0RB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1735_01 : ~halts (TM_from_str "1RB1RE_1RC0RC_1LD1RF_1LF1LE_---0LF_1RA0LG_1RF0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0LC_1RD1LF_1RF1RE_---0RF_1LA0RG_1LF0RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_1735_02 : ~halts (TM_from_str "1RB1RE_1RC0RC_1RD1RB_1LE0RA_---0LF_0LB0LG_1LF1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0LC_1LD1LB_1RE0LA_---0RF_0RB0RG_1RF1RA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1735_03 : ~halts (TM_from_str "1RB1RE_1RC0RD_1LD---_0RA1LA_0RG1LF_0LB1LE_0LD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0LD_1RD---_0LA1RA_0LG1RF_0RB1RE_0RD0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1735_04 : ~halts (TM_from_str "1RB1RE_1RC0RD_1LD1LB_1RA0LC_1RF---_0LG0RG_1RD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0LD_1RD1RB_1LA0RC_1LF---_0RG0LG_1LD0LB") (RWL_mod_FAR 40000 20000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1735_05 : ~halts (TM_from_str "1RB1RE_1RC0RD_1LD1LG_1RA0LE_1LC0LF_0LD0LB_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0LD_1RD1RG_1LA0RE_1RC0RF_0RD0RB_---0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1735_06 : ~halts (TM_from_str "1RB1RE_1RC0RD_1LD1RE_0LA0LE_1LF0RB_0LD1LG_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0LD_1RD1LE_0RA0RE_1RF0LB_0RD1RG_---1RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1735_07 : ~halts (TM_from_str "1RB1RE_1RC0RD_1RD0LC_0LE0RF_1LD1LC_1LA1RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0LD_1LD0RC_0RE0LF_1RD1RC_1RA1LG_1LA---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1735_08 : ~halts (TM_from_str "1RB1RE_1RC0RD_1RD1LF_0LE0RE_1LG1LC_---0LE_1LA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0LD_1LD1RF_0RE0LE_1RG1RC_---0RE_1RA0LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1735_09 : ~halts (TM_from_str "1RB1RE_1RC0RE_0RD---_1LE1RA_1LF1RE_1RF0LG_0LF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0LE_0LD---_1RE1LA_1RF1LE_1LF0RG_0RF0RA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1735_10 : ~halts (TM_from_str "1RB1RE_1RC0RE_1LD0LF_---1LB_1RA1RF_1LG1LC_1LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0LE_1RD0RF_---1RB_1LA1LF_1RG1RC_1RA0RG") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1735_11 : ~halts (TM_from_str "1RB1RE_1RC0RE_1LD1RF_1LB0LB_0LC1RA_1RD0RG_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0LE_1RD1LF_1RB0RB_0RC1LA_1LD0LG_1LD---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1735_12 : ~halts (TM_from_str "1RB1RE_1RC0RE_1RD---_0LB0RF_1LD0LE_0LA0RG_1LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0LE_1LD---_0RB0LF_1RD0RE_0RA0LG_1RG1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1735_13 : ~halts (TM_from_str "1RB1RE_1RC0RE_1RD0LF_1LE---_1RA1LF_0RA0LG_0LF1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0LE_1LD0RF_1RE---_1LA1RF_0LA0RG_0RF1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1735_14 : ~halts (TM_from_str "1RB1RE_1RC0RE_1RD1LA_0LA0LF_1LD1RA_1RB1LG_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0LE_1LD1RA_0RA0RF_1RD1LA_1LB1RG_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1735_15 : ~halts (TM_from_str "1RB1RE_1RC0RF_0LD---_0LF1LE_1LD0LB_1RA0LG_1LF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0LF_0RD---_0RF1RE_1RD0RB_1LA0RG_1RF0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1735_16 : ~halts (TM_from_str "1RB1RE_1RC0RF_0LD0LC_1RA0RE_1LC1RE_1LG1RF_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0LF_0RD0RC_1LA0LE_1RC1LE_1RG1LF_---1RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_1735_17 : ~halts (TM_from_str "1RB1RE_1RC0RF_0LD1RB_1LA0LE_1RG1LD_1LC1RA_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0LF_0RD1LB_1RA0RE_1LG1RD_1RC1LA_0LB---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1735_18 : ~halts (TM_from_str "1RB1RE_1RC0RF_0LD1RD_1RA1LE_1LD0LB_1RA0RG_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0LF_0RD1LD_1LA1RE_1RD0RB_1LA0LG_---0LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1735_19 : ~halts (TM_from_str "1RB1RE_1RC0RF_0LD1RE_1RA1LE_1LD0LB_1RA0RG_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0LF_0RD1LE_1LA1RE_1RD0RB_1LA0LG_---0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1735_20 : ~halts (TM_from_str "1RB1RE_1RC0RF_0LD1RG_0LE1LE_0LF0LC_1LA0RA_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0LF_0RD1LG_0RE1RE_0RF0RC_1RA0LA_1RD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1735_21 : ~halts (TM_from_str "1RB1RE_1RC0RF_0RD0RG_1LE---_1LB0LC_1RB0LD_1RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0LF_0LD0LG_1RE---_1RB0RC_1LB0RD_1LA1LB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1735_22 : ~halts (TM_from_str "1RB1RE_1RC0RF_1LD0LD_1LB1LE_1RA0LD_0RE0RG_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0LF_1RD0RD_1RB1RE_1LA0RD_0LE0LG_0LF---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1735_23 : ~halts (TM_from_str "1RB1RE_1RC0RF_1LD0RA_0LE0LD_0LF0RB_1LG1RB_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0LF_1RD0LA_0RE0RD_0RF0LB_1RG1LB_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1735_24 : ~halts (TM_from_str "1RB1RE_1RC0RF_1LD0RA_0LE0LD_0LF0RG_1LA1RB_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0LF_1RD0LA_0RE0RD_0RF0LG_1RA1LB_1LC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
