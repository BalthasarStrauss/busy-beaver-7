(* CTL7D_3874.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3874) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3874_00 : ~halts (TM_from_str "1RB0RF_1RC1LF_1LD1RE_1RF1LE_1LG0LC_1LC1RA_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1RF_1RD1LE_1LF1RE_1RG0RC_1RC1LA_---0RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3874_01 : ~halts (TM_from_str "1RB0RF_1RC1LG_1LD1RA_1LE0LD_1LB1LE_1RA1LB_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1RG_1RD1LA_1RE0RD_1RB1RE_1LA1RB_---0RA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3874_02 : ~halts (TM_from_str "1RB0RF_1RC1RB_0RD1RG_1LD1LE_0LA0LE_1RB---_0RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1LB_0LD1LG_1RD1RE_0RA0RE_1LB---_0LA0RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3874_03 : ~halts (TM_from_str "1RB0RF_1RC1RD_1LD1RA_0RE0LD_1LF---_1LG0RG_1LB0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1LD_1RD1LA_0LE0RD_1RF---_1RG0LG_1RB0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3874_04 : ~halts (TM_from_str "1RB0RF_1RC1RG_1LD0RG_---0LE_0LF1RC_1RA0LC_0LA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1LG_1RD0LG_---0RE_0RF1LC_1LA0RC_0RA1LG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3874_05 : ~halts (TM_from_str "1RB0RG_0LC0LD_1LE1LD_0LC1LB_1RF0LB_1RA1RE_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC0RD_1RE1RD_0RC1RB_1LF0RB_1LA1LE_1LF---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3874_06 : ~halts (TM_from_str "1RB0RG_0LC0RC_1RA1LD_1LE0LF_0LC0RE_0LD1LF_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC0LC_1LA1RD_1RE0RF_0RC0LE_0RD1RF_0LF---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3874_07 : ~halts (TM_from_str "1RB0RG_0LC0RC_1RE1LD_1LC0LA_---0RF_0RA1RA_0LA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC0LC_1LE1RD_1RC0RA_---0LF_0LA1LA_0RA1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3874_08 : ~halts (TM_from_str "1RB0RG_0LC1LA_---1LD_1LE1LD_0RF0LB_0RG1RF_1LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC1RA_---1RD_1RE1RD_0LF0RB_0LG1LF_1RG1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3874_09 : ~halts (TM_from_str "1RB0RG_0RC---_1RD0LD_0RE1LA_1LF0LB_1RF1LG_0LC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC---_1LD0RD_0LE1RA_1RF0RB_1LF1RG_0RC1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3874_10 : ~halts (TM_from_str "1RB0RG_0RC0LB_1LD---_1RE0RG_1LF0RD_1LA1LE_0RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0RB_1RD---_1LE0LG_1RF0LD_1RA1RE_0LB0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3874_11 : ~halts (TM_from_str "1RB0RG_0RC0LF_1RD1LE_1LC1RF_1LC0LC_0RA0RB_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0RF_1LD1RE_1RC1LF_1RC0RC_0LA0LB_1LB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3874_12 : ~halts (TM_from_str "1RB0RG_0RC0RA_1LD0LA_0LE0LD_1RE0LF_0LD1LB_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0LA_1RD0RA_0RE0RD_1LE0RF_0RD1RB_1RA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3874_13 : ~halts (TM_from_str "1RB0RG_0RC1LC_1LA1LD_1RE0LB_1RA0RF_1LD0LC_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1RC_1RA1RD_1LE0RB_1LA0LF_1RD0RC_---1LD") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3874_14 : ~halts (TM_from_str "1RB0RG_0RC1LD_1LA1RF_1LE0LD_1LB1LA_---1RD_1RE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1RD_1RA1LF_1RE0RD_1RB1RA_---1LD_1LE1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3874_15 : ~halts (TM_from_str "1RB0RG_0RC1RE_1LD0LD_1LE1LC_1RG0RF_---1RC_0LD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1LE_1RD0RD_1RE1RC_1LG0LF_---1LC_0RD1LA") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3874_16 : ~halts (TM_from_str "1RB0RG_0RC1RG_1LD1LG_0LE0LF_---0LF_1LB1LG_1RA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1LG_1RD1RG_0RE0RF_---0RF_1RB1RG_1LA1RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3874_17 : ~halts (TM_from_str "1RB0RG_0RC1RG_1RD1RB_1LE---_0LF1LF_1LA1LE_1RF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1LG_1LD1LB_1RE---_0RF1RF_1RA1RE_1LF0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3874_18 : ~halts (TM_from_str "1RB0RG_1LB0LC_1RD---_1LE0RA_1RD0LF_1LG0LE_1LE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RB0RC_1LD---_1RE0LA_1LD0RF_1RG0RE_1RE1RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3874_19 : ~halts (TM_from_str "1RB0RG_1LB1LC_0LD0LC_1RD0LE_1RA0RF_1RE0RD_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RB1RC_0RD0RC_1LD0RE_1LA0LF_1LE0LD_---0LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3874_20 : ~halts (TM_from_str "1RB0RG_1LB1LC_0RD---_1LG0LE_1RF0LD_1LE0RA_1LE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RB1RC_0LD---_1RG0RE_1LF0RD_1RE0LA_1RE1RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3874_21 : ~halts (TM_from_str "1RB0RG_1LC---_1RA1LD_0RE0LF_0LC1RC_1LD0LD_1LF0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC---_1LA1RD_0LE0RF_0RC1LC_1RD0RD_1RF0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3874_22 : ~halts (TM_from_str "1RB0RG_1LC0LD_1LD0LC_1RE1RA_0RF1RE_1RA0LB_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0RD_1RD0RC_1LE1LA_0LF1LE_1LA0RB_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3874_23 : ~halts (TM_from_str "1RB0RG_1LC0LE_1RA1LD_1LA1LG_---0LF_1LB0LC_0RA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0RE_1LA1RD_1RA1RG_---0RF_1RB0RC_0LA1RC") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3874_24 : ~halts (TM_from_str "1RB0RG_1LC0RC_1RF0RD_1RA0LE_0LB1LE_1LE1RC_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LC_1LF0LD_1LA0RE_0RB1RE_1RE1LC_---1RA") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
