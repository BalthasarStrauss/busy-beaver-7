(* CTL7D_5819.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5819) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5819_00 : ~halts (TM_from_str "1RB1LE_0LC1LF_---0RD_1RE---_1LB0RG_0LA0LF_0RF1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC1RF_---0LD_1LE---_1RB0LG_0RA0RF_0LF1LG") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5819_01 : ~halts (TM_from_str "1RB1LE_0RC0RA_1LD1RC_1LA0RF_1LC0LF_1LG0LA_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LA_1RD1LC_1RA0LF_1RC0RF_1RG0RA_0LB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5819_02 : ~halts (TM_from_str "1RB1LE_0RC0RB_1LB0RD_1LE1RF_1LF0RG_0LE0LA_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LB_1RB0LD_1RE1LF_1RF0LG_0RE0RA_1LC---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5819_03 : ~halts (TM_from_str "1RB1LE_0RC1LD_1LD---_0LD1RA_0RB0RF_1LG0RE_1LF1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1RD_1RD---_0RD1LA_0LB0LF_1RG0LE_1RF1RA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5819_04 : ~halts (TM_from_str "1RB1LE_0RC1LD_1RD---_1LA0RF_0LE1RA_1LF0RG_0RC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1RD_1LD---_1RA0LF_0RE1LA_1RF0LG_0LC0LD") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5819_05 : ~halts (TM_from_str "1RB1LE_0RC1RB_1LD0RB_1LA0RA_0LC0LF_0LG0LA_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LB_1RD0LB_1RA0LA_0RC0RF_0RG0RA_1RC---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5819_06 : ~halts (TM_from_str "1RB1LE_0RC1RG_0LD1RA_1LC1LD_0LF0LA_---1RB_1LA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LG_0RD1LA_1RC1RD_0RF0RA_---1LB_1RA1LC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5819_07 : ~halts (TM_from_str "1RB1LE_1LC0RA_1LF1LD_1RC1LA_1RF---_0LB0RG_1LB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LA_1RF1RD_1LC1RA_1LF---_0RB0LG_1RB0LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5819_08 : ~halts (TM_from_str "1RB1LE_1LC1RD_0RE0LD_1LC1LD_1RG0RF_1RB1RE_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LD_0LE0RD_1RC1RD_1LG0LF_1LB1LE_---0LA") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5819_09 : ~halts (TM_from_str "1RB1LE_1RC0LD_1RD1RC_1LA1LF_---1RB_0RG0LG_1LD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0RD_1LD1LC_1RA1RF_---1LB_0LG0RG_1RD0LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5819_10 : ~halts (TM_from_str "1RB1LE_1RC0RF_1LD---_0LD1RA_1RC0RB_0RC0RG_1LG0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LF_1RD---_0RD1LA_1LC0LB_0LC0LG_1RG0LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5819_11 : ~halts (TM_from_str "1RB1LE_1RC1RB_1LD0RG_0LF1LE_---0LC_0RF1LA_0LD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LB_1RD0LG_0RF1RE_---0RC_0LF1RA_0RD1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5819_12 : ~halts (TM_from_str "1RB1LE_1RC1RE_1LD1RA_1RC0LA_0RF0RG_1RA0RE_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LE_1RD1LA_1LC0RA_0LF0LG_1LA0LE_---0RC") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5819_13 : ~halts (TM_from_str "1RB1LF_0LC1RA_1RE0RD_0RB---_1RF1LG_0LA0LE_0RD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC1LA_1LE0LD_0LB---_1LF1RG_0RA0RE_0LD0RG") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5819_14 : ~halts (TM_from_str "1RB1LF_0LC1RE_1LD0RD_0RE0LA_1LB1RA_0LG1RD_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC1LE_1RD0LD_0LE0RA_1RB1LA_0RG1LD_0RC---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5819_15 : ~halts (TM_from_str "1RB1LF_0RC---_1RD0RB_1LE1RE_0LC1RA_0LG0LF_0LA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC---_1LD0LB_1RE1LE_0RC1LA_0RG0RF_0RA0LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5819_16 : ~halts (TM_from_str "1RB1LF_0RC0LE_1RD0RF_1LE---_1LB1LE_0LG0RA_1RF1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0RE_1LD0LF_1RE---_1RB1RE_0RG0LA_1LF1LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5819_17 : ~halts (TM_from_str "1RB1LF_0RC0RB_1RD---_1LE1RB_0LA0LE_0RB0LG_0LE0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0LB_1LD---_1RE1LB_0RA0RE_0LB0RG_0RE0RF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5819_18 : ~halts (TM_from_str "1RB1LF_0RC0RE_1LD---_0LD1RA_1LE0RF_---0RG_1RC0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0LE_1RD---_0RD1LA_1RE0LF_---0LG_1LC0LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5819_19 : ~halts (TM_from_str "1RB1LF_1LC0RA_0RE0LD_1LE---_1RA0RA_0LG0RF_1LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LA_0LE0RD_1RE---_1LA0LA_0RG0LF_1RA0RC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5819_20 : ~halts (TM_from_str "1RB1LF_1LC0RD_1LA0LB_1LB1RE_0RA0RB_1LB0LG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LD_1RA0RB_1RB1LE_0LA0LB_1RB0RG_1LA---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5819_21 : ~halts (TM_from_str "1RB1LF_1LC0RF_1LA0LD_1LE1LC_1RF1LB_---0RG_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LF_1RA0RD_1RE1RC_1LF1RB_---0LG_1RD1LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5819_22 : ~halts (TM_from_str "1RB1LF_1LC1RE_1LD0LC_1LA0RE_0RC0RA_0RE0LG_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LE_1RD0RC_1RA0LE_0LC0LA_0LE0RG_1RB---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5819_23 : ~halts (TM_from_str "1RB1LF_1RC---_1RD0LA_1LE0RG_0RB0LF_1RG0LE_0LA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC---_1LD0RA_1RE0LG_0LB0RF_1LG0RE_0RA1LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5819_24 : ~halts (TM_from_str "1RB1LF_1RC0LD_0LB0RE_---1LB_0RF1RE_1LG1LA_1LF0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0RD_0RB0LE_---1RB_0LF1LE_1RG1RA_1RF0LE") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
