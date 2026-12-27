(* CTL7D_3998.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3998) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3998_00 : ~halts (TM_from_str "1RB0RB_1LC1RF_0LA0LD_1RE0LF_0LE1RF_0RB0LG_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LF_0RA0RD_1LE0RF_0RE1LF_0LB0RG_---1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3998_01 : ~halts (TM_from_str "1RB0RB_1LC1RF_0LA0LD_1RE0LF_0RB---_0RB0LG_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LF_0RA0RD_1LE0RF_0LB---_0LB0RG_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3998_02 : ~halts (TM_from_str "1RB0RB_1LC1RF_1LE1LD_1LC0LC_1RA0LG_1LC0RE_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LF_1RE1RD_1RC0RC_1LA0RG_1RC0LE_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3998_03 : ~halts (TM_from_str "1RB0RB_1LC1RF_1RG1LD_0LE0LC_1RA1LE_---1RE_1LC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LF_1LG1RD_0RE0RC_1LA1RE_---1LE_1RC1LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3998_04 : ~halts (TM_from_str "1RB0RB_1RC0LE_0RD1RF_1LE---_1LB0LB_0LA0RG_0LC1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC0RE_0LD1LF_1RE---_1RB0RB_0RA0LG_0RC1LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3998_05 : ~halts (TM_from_str "1RB0RB_1RC1LB_1LD1RA_1LE0LD_1LB1RF_---1LG_0LD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC1RB_1RD1LA_1RE0RD_1RB1LF_---1RG_0RD0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3998_06 : ~halts (TM_from_str "1RB0RB_1RC1LD_0RD1RG_1LE0LB_0LF---_1LB1LF_0RB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC1RD_0LD1LG_1RE0RB_0RF---_1RB1RF_0LB0LA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3998_07 : ~halts (TM_from_str "1RB0RB_1RC1LD_1LA0RA_0LE1LF_1LG0RC_0RC---_1LB1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC1RD_1RA0LA_0RE1RF_1RG0LC_0LC---_1RB1RD") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3998_08 : ~halts (TM_from_str "1RB0RB_1RC1LD_1LA0RA_0LE1LG_1LF1LF_1LB1LD_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC1RD_1RA0LA_0RE1RG_1RF1RF_1RB1RD_0LC---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3998_09 : ~halts (TM_from_str "1RB0RC_0LC0RA_1RF1LD_0LE1LD_1LA1LC_---0RG_1LB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC0LA_1LF1RD_0RE1RD_1RA1RC_---0LG_1RB1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3998_10 : ~halts (TM_from_str "1RB0RC_0LC1LF_1RD0LD_1RE1LG_1LB0LA_1LE1LB_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC1RF_1LD0RD_1LE1RG_1RB0RA_1RE1RB_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3998_11 : ~halts (TM_from_str "1RB0RC_0LC1RE_1LF0LD_0LE1LD_1RA0RB_1LG1LA_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC1LE_1RF0RD_0RE1RD_1LA0LB_1RG1RA_---1RF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3998_12 : ~halts (TM_from_str "1RB0RC_0RC0RA_1RD1LE_0LC1RF_1LC0LC_1RG0LB_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC0LA_1LD1RE_0RC1LF_1RC0RC_1LG0RB_---0LE") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3998_13 : ~halts (TM_from_str "1RB0RC_0RC0RD_0RD---_0LE1LD_1RF0LF_1RG1LB_1LD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC0LD_0LD---_0RE1RD_1LF0RF_1LG1RB_1RD0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3998_14 : ~halts (TM_from_str "1RB0RC_0RC1LG_1LD1RF_1LE0LE_1LB0LF_1RB1RC_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC1RG_1RD1LF_1RE0RE_1RB0RF_1LB1LC_---1RA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3998_15 : ~halts (TM_from_str "1RB0RC_1LA0LF_1RF1LD_1LE1RB_1RA0LD_---0RG_1RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA0RF_1LF1RD_1RE1LB_1LA0RD_---0LG_1LA1LB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3998_16 : ~halts (TM_from_str "1RB0RC_1LA0RD_1LF0LB_1RE---_0LA0RA_1LG0RC_0LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA0LD_1RF0RB_1LE---_0RA0LA_1RG0LC_0RA0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3998_17 : ~halts (TM_from_str "1RB0RC_1LA1LC_0LG0LD_1LE0LB_1RF1LE_1LB0RE_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA1RC_0RG0RD_1RE0RB_1LF1RE_1RB0LE_---0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3998_18 : ~halts (TM_from_str "1RB0RC_1LB0LC_1RD0LD_1RE1LG_1LF0LA_1RD1LF_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RB0RC_1LD0RD_1LE1RG_1RF0RA_1LD1RF_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3998_19 : ~halts (TM_from_str "1RB0RC_1LC0LC_1LG1RD_0RC1LE_---0LF_1RC0LD_0LA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0RC_1RG1LD_0LC1RE_---0RF_1LC0RD_0RA1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3998_20 : ~halts (TM_from_str "1RB0RC_1LC0LD_1RA0LB_1LE0RB_---0LF_1LG1LB_0RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0RD_1LA0RB_1RE0LB_---0RF_1RG1RB_0LA0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3998_21 : ~halts (TM_from_str "1RB0RC_1LC0LD_1RA0LB_1LE0RB_0LC0LF_0LA0LG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0RD_1LA0RB_1RE0LB_0RC0RF_0RA0RG_0LD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3998_22 : ~halts (TM_from_str "1RB0RC_1LC0LD_1RA1LD_1RA0LE_1LF1RE_0RG0LB_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0RD_1LA1RD_1LA0RE_1RF1LE_0LG0RB_---1LF") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3998_23 : ~halts (TM_from_str "1RB0RC_1LC0LF_1RA0LD_1RE0LB_0LB0RG_1RA0RD_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0RF_1LA0RD_1LE0RB_0RB0LG_1LA0LD_1RC---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3998_24 : ~halts (TM_from_str "1RB0RC_1LC0LF_1RD0LB_1RA0RE_1LD1RG_0RG1LB_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0RF_1LD0RB_1LA0LE_1RD1LG_0LG1RB_1RA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
