(* CTL7D_2446.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2446) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2446_00 : ~halts (TM_from_str "1RB1LB_1RC1LG_0LD0RE_0LA1LD_0RF1LB_0LA0LF_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC1RG_0RD0LE_0RA1RD_0LF1RB_0RA0RF_---1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2446_01 : ~halts (TM_from_str "1RB1LC_0LA---_1LD0LC_1LE0RA_1RF1LE_1RB1RG_1RE0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA---_1RD0RC_1RE0LA_1LF1RE_1LB1LG_1LE0LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2446_02 : ~halts (TM_from_str "1RB1LC_0LA---_1LD1LG_0RE0LF_0RF1RE_1RA0RG_1LC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA---_1RD1RG_0LE0RF_0LF1LE_1LA0LG_1RC0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2446_03 : ~halts (TM_from_str "1RB1LC_0LA0RD_0LD1LC_1RE0LE_1RF1LG_1LA0LB_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA0LD_0RD1RC_1LE0RE_1LF1RG_1RA0RB_---0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2446_04 : ~halts (TM_from_str "1RB1LC_0LA0RE_0LD1LF_1LA0LD_1LA1RE_1LA0LG_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA0LE_0RD1RF_1RA0RD_1RA1LE_1RA0RG_---0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2446_05 : ~halts (TM_from_str "1RB1LC_0LA0RE_0LD1LF_1LA0LD_1LA1RE_1LG0LA_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA0LE_0RD1RF_1RA0RD_1RA1LE_1RG0RA_---0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2446_06 : ~halts (TM_from_str "1RB1LC_0LA1LD_1LA1LG_---1LE_0RF0LB_0RA1RF_1RB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1RD_1RA1RG_---1RE_0LF0RB_0LA1LF_1LB0RB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2446_07 : ~halts (TM_from_str "1RB1LC_0LA1RD_1LA0LA_1LF1RE_0RB1LB_---1RG_0RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1LD_1RA0RA_1RF1LE_0LB1RB_---1LG_0LA0LF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2446_08 : ~halts (TM_from_str "1RB1LC_0LA1RD_1LA0RE_0RF1RE_1RB1LB_---1RG_0RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1LD_1RA0LE_0LF1LE_1LB1RB_---1LG_0LA1LB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2446_09 : ~halts (TM_from_str "1RB1LC_0LC1RE_1RB1LD_1LC0LC_0RG1RF_0RB1RA_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RC1LE_1LB1RD_1RC0RC_0LG1LF_0LB1LA_---1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2446_10 : ~halts (TM_from_str "1RB1LC_0RC0RG_1RD0LG_1RE---_1LF0LE_1RA1LB_1RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC0LG_1LD0RG_1LE---_1RF0RE_1LA1RB_1LA0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2446_11 : ~halts (TM_from_str "1RB1LC_0RC1RG_1RD0RA_0RE1LF_1RF---_1LA0LD_1LF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC1LG_1LD0LA_0LE1RF_1LF---_1RA0RD_1RF1LA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2446_12 : ~halts (TM_from_str "1RB1LC_0RC1RG_1RD1LC_1LE0RA_1RC0LF_0LE1LE_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC1LG_1LD1RC_1RE0LA_1LC0RF_0RE1RE_0LE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2446_13 : ~halts (TM_from_str "1RB1LC_1LA0LF_0LD0LA_1RE0LG_1LF0RF_1RE1RD_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0RF_0RD0RA_1LE0RG_1RF0LF_1LE1LD_---1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2446_14 : ~halts (TM_from_str "1RB1LC_1LA0RD_1LD1LG_1RB0LE_1RD1LF_---0RA_1LE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LD_1RD1RG_1LB0RE_1LD1RF_---0LA_1RE0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2446_15 : ~halts (TM_from_str "1RB1LC_1LA0RD_1RD0LA_1LG1RE_0LF1RB_---1LD_1RF1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LD_1LD0RA_1RG1LE_0RF1LB_---1RD_1LF1LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2446_16 : ~halts (TM_from_str "1RB1LC_1LA0RE_1LD---_1LB1RG_1RB0LF_1LE0RG_0LD1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LE_1RD---_1RB1LG_1LB0RF_1RE0LG_0RD1LF") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2446_17 : ~halts (TM_from_str "1RB1LC_1LA1LD_0LD1LA_1RE1LC_0RF0RG_---1RE_1LA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_0RD1RA_1LE1RC_0LF0LG_---1LE_1RA0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2446_18 : ~halts (TM_from_str "1RB1LC_1LA1RB_0RD1LE_0RB1RD_0LG0RF_---1LG_0LA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LB_0LD1RE_0LB1LD_0RG0LF_---1RG_0RA1RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2446_19 : ~halts (TM_from_str "1RB1LC_1LA1RD_0LD0LA_0RE0RE_1LB0RF_1RG1LF_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LD_0RD0RA_0LE0LE_1RB0LF_1LG1RF_---1LD") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2446_20 : ~halts (TM_from_str "1RB1LC_1LA1RD_1LB0LD_0RE0RD_0LB0LF_1LF0LG_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LD_1RB0RD_0LE0LD_0RB0RF_1RF0RG_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2446_21 : ~halts (TM_from_str "1RB1LC_1LA1RE_0LD1LG_1LA1LD_0RF1RB_---1RE_1RC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LE_0RD1RG_1RA1RD_0LF1LB_---1LE_1LC0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2446_22 : ~halts (TM_from_str "1RB1LC_1LC---_1RF0RD_1RC0LE_1LD0LD_1LE0RG_1RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC---_1LF0LD_1LC0RE_1RD0RD_1RE0LG_1LA1LD") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2446_23 : ~halts (TM_from_str "1RB1LC_1LC0RD_0LE1LA_1RB1RA_1RD0LF_1RB0LG_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LD_0RE1RA_1LB1LA_1LD0RF_1LB0RG_---0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2446_24 : ~halts (TM_from_str "1RB1LC_1LC0RD_1LA0LC_1RE1RF_1RB1RE_1LG0RD_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LD_1RA0RC_1LE1LF_1LB1LE_1RG0LD_---1RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
