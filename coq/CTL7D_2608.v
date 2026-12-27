(* CTL7D_2608.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2608) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2608_00 : ~halts (TM_from_str "1RB0RE_1LC1RE_1LD0LC_0LE1LD_1RF0LE_1RA1RG_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LE_1RD0RC_0RE1RD_1LF0RE_1LA1LG_1LC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2608_01 : ~halts (TM_from_str "1RB0RE_1LC1RF_0LD0LC_1LE1RB_1RA1LE_1LA1RG_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LF_0RD0RC_1RE1LB_1LA1RE_1RA1LG_1LD---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2608_02 : ~halts (TM_from_str "1RB0RE_1RC---_1LD0RE_0LA0LC_1LC1RF_1RB1RG_1LC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC---_1RD0LE_0RA0RC_1RC1LF_1LB1LG_1RC0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2608_03 : ~halts (TM_from_str "1RB0RE_1RC0LB_1LD0RE_---1LB_1RG1RF_0RG1RE_1RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0RB_1RD0LE_---1RB_1LG1LF_0LG1LE_1LA0LD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2608_04 : ~halts (TM_from_str "1RB0RE_1RC0LB_1LD0RG_1RA0LE_1RD0LF_0LB1RC_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0RB_1RD0LG_1LA0RE_1LD0RF_0RB1LC_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2608_05 : ~halts (TM_from_str "1RB0RE_1RC0LG_1LD0RG_1RA0LA_0LF---_0LD1RF_0RF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0RG_1RD0LG_1LA0RA_0RF---_0RD1LF_0LF1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2608_06 : ~halts (TM_from_str "1RB0RE_1RC0RA_1RD1RB_1LE0LD_1LB0LF_0LG1RF_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0LA_1LD1LB_1RE0RD_1RB0RF_0RG1LF_---1RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2608_07 : ~halts (TM_from_str "1RB0RE_1RC0RD_1LD0RG_0LF0LA_1LC1RB_0LB---_0RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0LD_1RD0LG_0RF0RA_1RC1LB_0RB---_0LA0RA") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2608_08 : ~halts (TM_from_str "1RB0RE_1RC1LE_1LD---_0LE1LD_1RF1LF_1RA0LG_1LE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1RE_1RD---_0RE1RD_1LF1RF_1LA0RG_1RE0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2608_09 : ~halts (TM_from_str "1RB0RE_1RC1LF_1RD1RG_1LE1RA_0RA0LD_0LB1LB_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1RF_1LD1LG_1RE1LA_0LA0RD_0RB1RB_---1LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2608_10 : ~halts (TM_from_str "1RB0RE_1RC1RB_1LD0LF_0LE1LA_0RA0LC_1RB0LG_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1LB_1RD0RF_0RE1RA_0LA0RC_1LB0RG_---0LF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2608_11 : ~halts (TM_from_str "1RB0RE_1RC1RD_1RD---_1LE0RF_1RA0LD_1LG0RG_0LE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1LD_1LD---_1RE0LF_1LA0RD_1RG0LG_0RE1LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2608_12 : ~halts (TM_from_str "1RB0RF_0LB0LC_1RD0LG_1RE1RF_1LF---_1LG0RD_0LA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RB0RC_1LD0RG_1LE1LF_1RF---_1RG0LD_0RA1RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2608_13 : ~halts (TM_from_str "1RB0RF_0LC0RA_---1LD_0LE1LB_1LA1LF_1LG0LE_0RC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC0LA_---1RD_0RE1RB_1RA1RF_1RG0RE_0LC0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2608_14 : ~halts (TM_from_str "1RB0RF_0LC1LC_---0RD_1LE0LA_0LF1LA_1RG0LG_1RD1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC1RC_---0LD_1RE0RA_0RF1RA_1LG0RG_1LD1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2608_15 : ~halts (TM_from_str "1RB0RF_0LC1RB_1RD1LC_1RG1LE_---0LF_0RB0LD_1LB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC1LB_1LD1RC_1LG1RE_---0RF_0LB0RD_1RB0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2608_16 : ~halts (TM_from_str "1RB0RF_0RC---_1LD0LA_1RE0LF_0LG1RC_1RG0LD_1RE1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC---_1RD0RA_1LE0RF_0RG1LC_1LG0RD_1LE1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2608_17 : ~halts (TM_from_str "1RB0RF_0RC---_1LD1RE_1LE0LG_1RA0LD_1LB0RD_1LD0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC---_1RD1LE_1RE0RG_1LA0RD_1RB0LD_1RD0LG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2608_18 : ~halts (TM_from_str "1RB0RF_0RC---_1RD0LD_0RE1LA_1LF0LB_1RG1LG_0LC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC---_1LD0RD_0LE1RA_1RF0RB_1LG1RG_0RC1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2608_19 : ~halts (TM_from_str "1RB0RF_0RC0RE_1LD1RG_1LE0LD_1RA1LE_1LA0LC_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0LE_1RD1LG_1RE0RD_1LA1RE_1RA0RC_0LB---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2608_20 : ~halts (TM_from_str "1RB0RF_0RC1RE_1LD0LF_1LB1LD_1RC0LE_1RG0RD_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC1LE_1RD0RF_1RB1RD_1LC0RE_1LG0LD_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2608_21 : ~halts (TM_from_str "1RB0RF_1LB0LC_1RD0LD_1RE1LG_0LA1LA_1LE1RD_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RB0RC_1LD0RD_1LE1RG_0RA1RA_1RE1LD_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2608_22 : ~halts (TM_from_str "1RB0RF_1LB1RC_1RA1LD_1RA1LE_0RC0LD_0RG0RE_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RB1LC_1LA1RD_1LA1RE_0LC0RD_0LG0LE_---0RB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2608_23 : ~halts (TM_from_str "1RB0RF_1LC---_0LF1LD_1LE1RG_1LC0LB_1RG0LB_0RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC---_0RF1RD_1RE1LG_1RC0RB_1LG0RB_0LA0LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2608_24 : ~halts (TM_from_str "1RB0RF_1LC---_1LG1LD_1LE1LC_0RA0LD_1RE0RG_1RF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC---_1RG1RD_1RE1RC_0LA0RD_1LE0LG_1LF0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
