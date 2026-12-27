(* CTL7D_3322.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3322) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3322_00 : ~halts (TM_from_str "1RB1LC_1LA0RE_1RD0LF_1RE0LD_1LF1RE_1LG1LA_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LE_1LD0RF_1LE0RD_1RF1LE_1RG1RA_---1LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3322_01 : ~halts (TM_from_str "1RB1LC_1LA0RF_1LD0LD_1RE1LE_1LA1RA_---0RG_0RD1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LF_1RD0RD_1LE1RE_1RA1LA_---0LG_0LD1LE") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3322_02 : ~halts (TM_from_str "1RB1LC_1LA0RG_0LD0LB_0LE0LF_1RF---_0RB1LC_1LB0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LG_0RD0RB_0RE0RF_1LF---_0LB1RC_1RB0LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3322_03 : ~halts (TM_from_str "1RB1LC_1LA0RG_1RD0LA_---0RE_1RA0LF_0LA---_1RB1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LG_1LD0RA_---0LE_1LA0RF_0RA---_1LB1LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3322_04 : ~halts (TM_from_str "1RB1LC_1LA0RG_1RD0LA_1RE1LE_---1RF_0RG1RB_1LC1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LG_1LD0RA_1LE1RE_---1LF_0LG1LB_1RC1LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3322_05 : ~halts (TM_from_str "1RB1LC_1LA1LB_0LD0RG_1RE1RA_0RF0RC_0LB1RE_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RB_0RD0LG_1LE1LA_0LF0LC_0RB1LE_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3322_06 : ~halts (TM_from_str "1RB1LC_1LA1LB_1RD1LF_1RA1RE_0RG0RC_0RA0LA_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RB_1LD1RF_1LA1LE_0LG0LC_0LA0RA_---0RF") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3322_07 : ~halts (TM_from_str "1RB1LC_1LA1LD_1RD1LB_0LA1RE_1RB0RF_0LD1RG_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1LD1RB_0RA1LE_1LB0LF_0RD1LG_---1LE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3322_08 : ~halts (TM_from_str "1RB1LC_1LA1RB_0LD0LA_0RE0LD_1RF1RB_1RG0LF_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LB_0RD0RA_0LE0RD_1LF1LB_1LG0RF_1LD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3322_09 : ~halts (TM_from_str "1RB1LC_1LA1RD_1LA0LF_1LF1RE_1RB0RD_0LE1LG_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LD_1RA0RF_1RF1LE_1LB0LD_0RE1RG_---0RA") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3322_10 : ~halts (TM_from_str "1RB1LC_1LA1RD_1LA0RG_0RE0LE_1RF0RA_0RA---_0LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LD_1RA0LG_0LE0RE_1LF0LA_0LA---_0RA0RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3322_11 : ~halts (TM_from_str "1RB1LC_1LA1RD_1RB0LE_0RB1RC_---1LF_0LG1LF_1LC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LD_1LB0RE_0LB1LC_---1RF_0RG1RF_1RC0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3322_12 : ~halts (TM_from_str "1RB1LC_1LA1RE_0LD0LA_1RE0LG_1RB0RF_1RE1RD_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LE_0RD0RA_1LE0RG_1LB0LF_1LE1LD_---1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3322_13 : ~halts (TM_from_str "1RB1LC_1LA1RF_0LD0LA_1RE0LD_1LE1RB_1RG0RD_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LF_0RD0RA_1LE0RD_1RE1LB_1LG0LD_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3322_14 : ~halts (TM_from_str "1RB1LC_1LA1RF_1RD0LA_1LC1LE_1LB1RB_0RG0RE_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LF_1LD0RA_1RC1RE_1RB1LB_0LG0LE_---0LD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3322_15 : ~halts (TM_from_str "1RB1LC_1LA1RF_1RD0LG_0RE0LD_1LB0LC_---0RD_0RE1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LF_1LD0RG_0LE0RD_1RB0RC_---0LD_0LE1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3322_16 : ~halts (TM_from_str "1RB1LC_1LC0LC_1RD0LB_1RF0RE_1RD1RG_1LA---_1LG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0RC_1LD0RB_1LF0LE_1LD1LG_1RA---_1RG0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3322_17 : ~halts (TM_from_str "1RB1LC_1LC0LF_0RG1RD_0RA1RE_1LB1RC_1LB1LF_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0RF_0LG1LD_0LA1LE_1RB1LC_1RB1RF_---1LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3322_18 : ~halts (TM_from_str "1RB1LC_1LC0RD_1RE1LA_1LA1RA_1RB1LF_---0LG_1RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LD_1LE1RA_1RA1LA_1LB1RF_---0RG_1LE0RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3322_19 : ~halts (TM_from_str "1RB1LC_1LC0RE_0LA1LD_0LE0LA_0RF0LG_1LA1RF_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LE_0RA1RD_0RE0RA_0LF0RG_1RA1LF_0RE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3322_20 : ~halts (TM_from_str "1RB1LC_1LC0RE_1RG0RD_0RA0LE_1LF---_0LB1LC_1LG1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LE_1LG0LD_0LA0RE_1RF---_0RB1RC_1RG1LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3322_21 : ~halts (TM_from_str "1RB1LC_1LC0RF_1LG0LD_0LE1LA_1RF0LE_1LD1RF_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LF_1RG0RD_0RE1RA_1LF0RE_1RD1LF_---0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3322_22 : ~halts (TM_from_str "1RB1LC_1LC1LA_1LG0LD_1LE0LA_1RF1LE_1LB0RE_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1RA_1RG0RD_1RE0RA_1LF1RE_1RB0LE_---1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3322_23 : ~halts (TM_from_str "1RB1LC_1LC1RD_0LF1LA_1RG0RE_1LC1RA_1RB0LC_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1LD_0RF1RA_1LG0LE_1RC1LA_1LB0RC_1LB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3322_24 : ~halts (TM_from_str "1RB1LC_1LC1RD_1LG1RD_0RB1LE_---0LF_1RD0LD_1RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1LD_1RG1LD_0LB1RE_---0RF_1LD0RD_1LA0LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
