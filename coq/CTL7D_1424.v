(* CTL7D_1424.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1424) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1424_00 : ~halts (TM_from_str "1RB1RB_1RC1RG_1LD0RF_1RA0LE_1LA1LD_0RG---_1RD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC1LG_1RD0LF_1LA0RE_1RA1RD_0LG---_1LD0RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1424_01 : ~halts (TM_from_str "1RB1RB_1RC1RG_1LD1LE_1LA0LC_0RF1LC_---1LB_1RF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC1LG_1RD1RE_1RA0RC_0LF1RC_---1RB_1LF0LA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1424_02 : ~halts (TM_from_str "1RB1RC_0LA---_0RD1LG_1LE0LC_1RF1LE_1LC0RE_1LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RA---_0LD1RG_1RE0RC_1LF1RE_1RC0LE_1RA0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1424_03 : ~halts (TM_from_str "1RB1RC_0LA---_1LD0LE_1RG1LE_1RF1LC_1RA0RG_1LD1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RA---_1RD0RE_1LG1RE_1LF1RC_1LA0LG_1RD1LF") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1424_04 : ~halts (TM_from_str "1RB1RC_0LA---_1LD1RE_1LF0RC_1RD0RG_1LE1LG_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RA---_1RD1LE_1RF0LC_1LD0LG_1RE1RG_1LA0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1424_05 : ~halts (TM_from_str "1RB1RC_0LA---_1LD1RF_---1LE_1LF0LA_1RA1LG_0LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RA---_1RD1LF_---1RE_1RF0RA_1LA1RG_0RD0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1424_06 : ~halts (TM_from_str "1RB1RC_0LA---_1LD1RF_0RB1LE_1LF0LD_0RA1LG_0LD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RA---_1RD1LF_0LB1RE_1RF0RD_0LA1RG_0RD0RC") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1424_07 : ~halts (TM_from_str "1RB1RC_0LA---_1LD1RF_0RB1LE_1LF0LD_0RA1LG_1RD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RA---_1RD1LF_0LB1RE_1RF0RD_0LA1RG_1LD0RC") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1424_08 : ~halts (TM_from_str "1RB1RC_0LA---_1LD1RF_1RB1LE_1LF0RF_0RA1LG_0LD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RA---_1RD1LF_1LB1RE_1RF0LF_0LA1RG_0RD0RC") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1424_09 : ~halts (TM_from_str "1RB1RC_0LA---_1RD1LC_1RE0RC_1LF1RA_1LG0LF_1LC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RA---_1LD1RC_1LE0LC_1RF1LA_1RG0RF_1RC0RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1424_10 : ~halts (TM_from_str "1RB1RC_0LA---_1RD1RE_0RE0LF_1RF1RA_1LG0LF_1LD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RA---_1LD1LE_0LE0RF_1LF1LA_1RG0RF_1RD1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1424_11 : ~halts (TM_from_str "1RB1RC_0LA0LD_1LD---_1RE1RD_1LF0RA_0RB0LG_1LD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RA0RD_1RD---_1LE1LD_1RF0LA_0LB0RG_1RD0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1424_12 : ~halts (TM_from_str "1RB1RC_0LA0LD_1LD---_1RE1RD_1LF0RA_1RB0LG_1LD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RA0RD_1RD---_1LE1LD_1RF0LA_1LB0RG_1RD0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1424_13 : ~halts (TM_from_str "1RB1RC_0LA0LD_1LD---_1RE1RD_1LF0RA_1RC0LG_1LD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RA0RD_1RD---_1LE1LD_1RF0LA_1LC0RG_1RD0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1424_14 : ~halts (TM_from_str "1RB1RC_0LA0LD_1LD1RC_---1LE_1LF1LB_0LG0LF_1RG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RA0RD_1RD1LC_---1RE_1RF1RB_0RG0RF_1LG0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1424_15 : ~halts (TM_from_str "1RB1RC_0LA0LD_1RD---_1RE1RG_1LF0LB_1LA1LE_0RD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RA0RD_1LD---_1LE1LG_1RF0RB_1RA1RE_0LD1LA") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1424_16 : ~halts (TM_from_str "1RB1RC_0LA0LD_1RD1RG_1RE0RC_1LF0LA_1LB0LF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RA0RD_1LD1LG_1LE0LC_1RF0RA_1RB0RF_1LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1424_17 : ~halts (TM_from_str "1RB1RC_0LA0LD_1RD1RG_1RE0RC_1LF1RD_1LB0LF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RA0RD_1LD1LG_1LE0LC_1RF1LD_1RB0RF_1LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1424_18 : ~halts (TM_from_str "1RB1RC_0LA0LE_0RD---_0RE0LG_1RF1RA_1LD0RG_1LF0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RA0RE_0LD---_0LE0RG_1LF1LA_1RD0LG_1RF0RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1424_19 : ~halts (TM_from_str "1RB1RC_0LA0LE_1RD---_1LB1RG_1RF0LF_1RD1LE_1RG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RA0RE_1LD---_1RB1LG_1LF0RF_1LD1RE_1LG0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1424_20 : ~halts (TM_from_str "1RB1RC_0LA0RA_1LD---_1RB0RE_1RG1LF_0LE0LF_1RD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RA0LA_1RD---_1LB0LE_1LG1RF_0RE0RF_1LD0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1424_21 : ~halts (TM_from_str "1RB1RC_0LA0RA_1LD---_1RE1RD_1LF0RE_1RB0LG_1LF0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RA0LA_1RD---_1LE1LD_1RF0LE_1LB0RG_1RF0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1424_22 : ~halts (TM_from_str "1RB1RC_0LA0RA_1LD---_1RE1RD_1LF0RG_1RB0LG_1LF0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RA0LA_1RD---_1LE1LD_1RF0LG_1LB0RG_1RF0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1424_23 : ~halts (TM_from_str "1RB1RC_0LA0RA_1LD1LE_---1LE_1LF0LG_1LG1RF_1LA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RA0LA_1RD1RE_---1RE_1RF0RG_1RG1LF_1RA1RC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1424_24 : ~halts (TM_from_str "1RB1RC_0LA0RA_1LD1LF_---1RE_1LA1LC_1LG0LE_1LE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RA0LA_1RD1RF_---1LE_1RA1RC_1RG0RE_1RE1LG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
