(* CTL7D_1536.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1536) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1536_00 : ~halts (TM_from_str "1RB1LD_1RC0RF_1RD1LA_1LA1LE_0LG0LD_1RF1RB_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LF_1LD1RA_1RA1RE_0RG0RD_1LF1LB_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1536_01 : ~halts (TM_from_str "1RB1LD_1RC0RG_1LA0RD_1RB0LE_1RF0LD_1RB---_0LF1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LG_1RA0LD_1LB0RE_1LF0RD_1LB---_0RF1LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1536_02 : ~halts (TM_from_str "1RB1LD_1RC0RG_1LD1RE_1RG1LC_1LA0RF_---1LG_0LA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LG_1RD1LE_1LG1RC_1RA0LF_---1RG_0RA0LA") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1536_03 : ~halts (TM_from_str "1RB1LD_1RC0RG_1RD1LG_1LA1LE_0LF1RF_---0LA_0LC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LG_1LD1RG_1RA1RE_0RF1LF_---0RA_0RC1LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1536_04 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LA0RB_1RE0LB_1LG1RF_1RD---_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1RB_0RA0LB_1LE0RB_1RG1LF_1LD---_1LA0RG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1536_05 : ~halts (TM_from_str "1RB1LD_1RC1LB_0LD1RC_1LF1RE_1LA0RC_---0LG_1LB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1RB_0RD1LC_1RF1LE_1RA0LC_---0RG_1RB0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1536_06 : ~halts (TM_from_str "1RB1LD_1RC1LB_1LA0RB_1LE1LA_1RG0LF_1LB0LG_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1RB_1RA0LB_1RE1RA_1LG0RF_1RB0RG_---1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1536_07 : ~halts (TM_from_str "1RB1LD_1RC1LB_1RD0LC_1RE1RG_1RF0RA_0LB1LE_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1RB_1LD0RC_1LE1LG_1LF0LA_0RB1RE_---0RE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1536_08 : ~halts (TM_from_str "1RB1LD_1RC1LG_1RD---_1RE0LF_1LA1RG_1LA0LD_1RE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1RG_1LD---_1LE0RF_1RA1LG_1RA0RD_1LE0LA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1536_09 : ~halts (TM_from_str "1RB1LD_1RC1RD_1LA0RE_0LA0LB_0LA1RF_1RG1RC_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LD_1RA0LE_0RA0RB_0RA1LF_1LG1LC_---0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1536_10 : ~halts (TM_from_str "1RB1LD_1RC1RE_1LA1RC_0LC0LA_0RB1RF_0RG0RB_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LE_1RA1LC_0RC0RA_0LB1LF_0LG0LB_---1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1536_11 : ~halts (TM_from_str "1RB1LD_1RC1RF_1LA---_1RB0LE_1LD0LD_1LF0RG_0LG1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LF_1RA---_1LB0RE_1RD0RD_1RF0LG_0RG1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1536_12 : ~halts (TM_from_str "1RB1LD_1RC1RF_1LA0RA_0LC0LE_0LD0RA_1RG1RD_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LF_1RA0LA_0RC0RE_0RD0LA_1LG1LD_1RA---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1536_13 : ~halts (TM_from_str "1RB1LD_1RC1RF_1RD1RG_1LE0LA_1LA0LE_0RE0RB_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LF_1LD1LG_1RE0RA_1RA0RE_0LE0LB_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1536_14 : ~halts (TM_from_str "1RB1LD_1RC1RG_0LD---_1RF0LE_1LA0RF_1LE0RA_0RF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LG_0RD---_1LF0RE_1RA0LF_1RE0LA_0LF0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1536_15 : ~halts (TM_from_str "1RB1LE_0LC---_0LA1RD_1LA1RF_1LF0LA_0RC1LG_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC---_0RA1LD_1RA1LF_1RF0RA_0LC1RG_1LA0RD") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1536_16 : ~halts (TM_from_str "1RB1LE_0LC---_0RA1RD_1LA1RF_1LF0LA_0RC1LG_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC---_0LA1LD_1RA1LF_1RF0RA_0LC1RG_1LA0RD") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1536_17 : ~halts (TM_from_str "1RB1LE_0LC---_1RD1RC_1LA0RF_0LG1LF_1RC0LA_1LC1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC---_1LD1LC_1RA0LF_0RG1RF_1LC0RA_1RC1RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1536_18 : ~halts (TM_from_str "1RB1LE_0LC---_1RD1RD_1LA1RF_1LF0LA_0RC1LG_0LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC---_1LD1LD_1RA1LF_1RF0RA_0LC1RG_0RA0RD") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1536_19 : ~halts (TM_from_str "1RB1LE_0LC0LB_1RF1RD_1LA0RE_1RC1LG_1LB---_0RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC0RB_1LF1LD_1RA0LE_1LC1RG_1RB---_0LA0RA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1536_20 : ~halts (TM_from_str "1RB1LE_0LC0RE_1RD1LC_1RF1LE_1RB0LC_1RG0RA_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC0LE_1LD1RC_1LF1RE_1LB0RC_1LG0LA_---1RD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1536_21 : ~halts (TM_from_str "1RB1LE_0LC1RD_---1LA_0LC0RF_1RF0LB_1RG0LF_1LC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC1LD_---1RA_0RC0LF_1LF0RB_1LG0RF_1RC1LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1536_22 : ~halts (TM_from_str "1RB1LE_0RC---_1LC1RD_1RF0RA_0LA1LE_0RG0LC_0LA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC---_1RC1LD_1LF0LA_0RA1RE_0LG0RC_0RA0LF") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1536_23 : ~halts (TM_from_str "1RB1LE_0RC---_1RD1RF_1LA0LC_0LA0RG_0RE1RA_0LF0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC---_1LD1LF_1RA0RC_0RA0LG_0LE1LA_0RF0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1536_24 : ~halts (TM_from_str "1RB1LE_0RC0LB_1LD1RF_1LA---_1LB1RB_1RD0RG_0RE1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0RB_1RD1LF_1RA---_1RB1LB_1LD0LG_0LE1LE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
