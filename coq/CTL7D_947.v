(* CTL7D_947.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 947) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_947_00 : ~halts (TM_from_str "1RB1LC_1LA---_1LD0LA_0RE1LG_0LA1RF_1LA1RD_1RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA---_1RD0RA_0LE1RG_0RA1LF_1RA1LD_1LA0RF") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_947_01 : ~halts (TM_from_str "1RB1LC_1LA---_1LD0LA_0RE1LG_0LG1RF_1LA1RD_0LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA---_1RD0RA_0LE1RG_0RG1LF_1RA1LD_0RA0RF") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_947_02 : ~halts (TM_from_str "1RB1LC_1LA---_1LD0LA_0RE1LG_1LD1RF_1LA1RD_1RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA---_1RD0RA_0LE1RG_1RD1LF_1RA1LD_1LA0RF") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_947_03 : ~halts (TM_from_str "1RB1LC_1LA---_1LD0LA_0RE1LG_1LG1RF_1LA1RD_0LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA---_1RD0RA_0LE1RG_1RG1LF_1RA1LD_0RA0RF") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_947_04 : ~halts (TM_from_str "1RB1LC_1LA---_1LD0LA_0RE1LG_1RB1RF_1LA1RD_1RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA---_1RD0RA_0LE1RG_1LB1LF_1RA1LD_1LA0RF") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_947_05 : ~halts (TM_from_str "1RB1LC_1LA---_1LD0LA_0RE1LG_1RG1RF_1LA1RD_1RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA---_1RD0RA_0LE1RG_1LG1LF_1RA1LD_1LA0RF") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_947_06 : ~halts (TM_from_str "1RB1LC_1LA---_1LD0LE_1LE0LC_0LF1RD_1RG0RD_0RF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA---_1RD0RE_1RE0RC_0RF1LD_1LG0LD_0LF0LA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_947_07 : ~halts (TM_from_str "1RB1LC_1LA---_1LD0LG_0LE0LD_1RE0RF_1LG1RF_1RF1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA---_1RD0RG_0RE0RD_1LE0LF_1RG1LF_1LF1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_947_08 : ~halts (TM_from_str "1RB1LC_1LA---_1LD0LG_0LE1LB_1RE0RF_1RG1RE_1RB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA---_1RD0RG_0RE1RB_1LE0LF_1LG1LE_1LB0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_947_09 : ~halts (TM_from_str "1RB1LC_1LA---_1LD0LG_1RE0LC_0RF0RD_0RA1RG_0LE1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA---_1RD0RG_1LE0RC_0LF0LD_0LA1LG_0RE1RA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_947_10 : ~halts (TM_from_str "1RB1LC_1LA---_1LD0RD_0RE1LG_0RG1RF_1LA1RD_0LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA---_1RD0LD_0LE1RG_0LG1LF_1RA1LD_0RA0RF") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_947_11 : ~halts (TM_from_str "1RB1LC_1LA---_1LD0RD_0RE1LG_1RF1RF_1LA1RD_0LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA---_1RD0LD_0LE1RG_1LF1LF_1RA1LD_0RA0RF") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_947_12 : ~halts (TM_from_str "1RB1LC_1LA---_1LD1LC_1RE0LD_0LA1RF_0RA1RG_1LE0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA---_1RD1RC_1LE0RD_0RA1LF_0LA1LG_1RE0LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_947_13 : ~halts (TM_from_str "1RB1LC_1LA---_1LD1LC_1RE0LD_0LA1RF_0RA1RG_1RG0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA---_1RD1RC_1LE0RD_0RA1LF_0LA1LG_1LG0LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_947_14 : ~halts (TM_from_str "1RB1LC_1LA---_1RD0LE_0RA0LC_0RF1RB_0LG1RF_1RE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA---_1LD0RE_0LA0RC_0LF1LB_0RG1LF_1LE0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_947_15 : ~halts (TM_from_str "1RB1LC_1LA---_1RD0LG_0RF0RE_0RA0LC_1LG1RD_1LC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA---_1LD0RG_0LF0LE_0LA0RC_1RG1LD_1RC0RC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_947_16 : ~halts (TM_from_str "1RB1LC_1LA---_1RD0LG_0RF0RE_1RD0LC_0LA0RA_1LC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA---_1LD0RG_0LF0LE_1LD0RC_0RA0LA_1RC0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_947_17 : ~halts (TM_from_str "1RB1LC_1LA---_1RD0LG_1RB1RE_1LE0RF_0LA1RD_1RF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA---_1LD0RG_1LB1LE_1RE0LF_0RA1LD_1LF0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_947_18 : ~halts (TM_from_str "1RB1LC_1LA---_1RD0LG_1RB1RE_1LE0RF_0LD1RD_1LC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA---_1LD0RG_1LB1LE_1RE0LF_0RD1LD_1RC0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_947_19 : ~halts (TM_from_str "1RB1LC_1LA---_1RD1LC_0LE0LD_0RF0LC_1RF0RG_1RA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA---_1LD1RC_0RE0RD_0LF0RC_1LF0LG_1LA0LC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_947_20 : ~halts (TM_from_str "1RB1LC_1LA---_1RD1LD_1LF0LE_1LG0LC_1RF1RG_1LA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA---_1LD1RD_1RF0RE_1RG0RC_1LF1LG_1RA0LF") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_947_21 : ~halts (TM_from_str "1RB1LC_1LA---_1RD1LF_1RA1RE_0RG0RC_1RD0LA_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA---_1LD1RF_1LA1LE_0LG0LC_1LD0RA_---1RB") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_947_22 : ~halts (TM_from_str "1RB1LC_1LA---_1RD1LF_1RA1RE_1RG0RC_0RA0LA_1RC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA---_1LD1RF_1LA1LE_1LG0LC_0LA0RA_1LC0RF") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_947_23 : ~halts (TM_from_str "1RB1LC_1LA0LA_1LD1RF_0RE0LB_1RG1RC_---0RD_1LB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0RA_1RD1LF_0LE0RB_1LG1LC_---0LD_1RB1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_947_24 : ~halts (TM_from_str "1RB1LC_1LA0LC_0RD1LG_1RE0LD_1RF---_0RC1RB_0LD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0RC_0LD1RG_1LE0RD_1LF---_0LC1LB_0RD0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
