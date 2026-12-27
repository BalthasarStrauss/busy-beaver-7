(* CTL7D_5614.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5614) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5614_00 : ~halts (TM_from_str "1RB0RB_1LC1RG_0LD1LC_0RE0LA_1LD1RF_0RA1RE_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LG_0RD1RC_0LE0RA_1RD1LF_0LA1LE_0LA---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5614_01 : ~halts (TM_from_str "1RB0RB_1RC0LF_1LD1LE_---0LC_1RE1RA_1LG0LE_1RD1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC0RF_1RD1RE_---0RC_1LE1LA_1RG0RE_1LD1RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5614_02 : ~halts (TM_from_str "1RB0RC_0LA0LD_1LD1RD_0RE1RA_---1RF_1LG1LF_0RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RA0RD_1RD1LD_0LE1LA_---1LF_1RG1RF_0LA0RF") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5614_03 : ~halts (TM_from_str "1RB0RC_0RC0RA_0RD0RB_0RE0RG_1LF---_0LF0RA_1LG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC0LA_0LD0LB_0LE0LG_1RF---_0RF0LA_1RG0RA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5614_04 : ~halts (TM_from_str "1RB0RC_1LA0RE_0LC1RD_0RB---_0RF1LG_1LG0RD_0LF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA0LE_0RC1LD_0LB---_0LF1RG_1RG0LD_0RF0LA") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5614_05 : ~halts (TM_from_str "1RB0RC_1LC0RA_1RD1LC_0LB1RE_---1RF_1RA0LG_0RE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LA_1LD1RC_0RB1LE_---1LF_1LA0RG_0LE1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5614_06 : ~halts (TM_from_str "1RB0RC_1LC1LA_0RE1RD_1LF1RC_1LA---_0RA0LG_0LF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1RA_0LE1LD_1RF1LC_1RA---_0LA0RG_0RF0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5614_07 : ~halts (TM_from_str "1RB0RC_1LC1LD_1RE0RD_0RF1LB_0RA1RF_---1RG_1RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1RD_1LE0LD_0LF1RB_0LA1LF_---1LG_1LA0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5614_08 : ~halts (TM_from_str "1RB0RC_1LC1RA_1RA0LD_1LE1LF_0RA0LE_1LG1LD_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LA_1LA0RD_1RE1RF_0LA0RE_1RG1RD_---1LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5614_09 : ~halts (TM_from_str "1RB0RC_1LC1RD_0LE0LD_0RB1RB_0RD1LF_1LG1LA_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LD_0RE0RD_0LB1LB_0LD1RF_1RG1RA_---1RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5614_10 : ~halts (TM_from_str "1RB0RC_1RC1LD_1LB1RC_1LE0LB_1LF1LG_1RF0RG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC1RD_1RB1LC_1RE0RB_1RF1RG_1LF0LG_---0LA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5614_11 : ~halts (TM_from_str "1RB0RD_0RC1RC_0LD1RB_1LE0RG_1LF0LE_1RA0RB_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC1LC_0RD1LB_1RE0LG_1RF0RE_1LA0LB_1RD---") (RWL_mod_FAR 40000 20000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5614_12 : ~halts (TM_from_str "1RB0RD_0RC1RE_1LD0LG_0LE---_0RA0LF_1LG0LC_1RA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC1LE_1RD0RG_0RE---_0LA0RF_1RG0RC_1LA0LC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5614_13 : ~halts (TM_from_str "1RB0RD_1LC0LG_1RF1RD_0RA1RE_1RC---_1LB0LD_0RC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0RG_1LF1LD_0LA1LE_1LC---_1RB0RD_0LC0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5614_14 : ~halts (TM_from_str "1RB0RD_1LC0RA_1RA0LB_1LE1RA_1LF0LG_0RA0LE_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LA_1LA0RB_1RE1LA_1RF0RG_0LA0RE_0RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5614_15 : ~halts (TM_from_str "1RB0RD_1LC0RD_0LC1RA_0RE0LD_0RF---_0RB0RG_1LG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LD_0RC1LA_0LE0RD_0LF---_0LB0LG_1RG0LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5614_16 : ~halts (TM_from_str "1RB0RD_1LC0RD_1LF0LD_1RE0RB_1RA---_1LC1LG_0LG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LD_1RF0RD_1LE0LB_1LA---_1RC1RG_0RG0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5614_17 : ~halts (TM_from_str "1RB0RD_1RC---_1RD0RF_1LE0RC_1LD0RA_1LG0LC_0LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC---_1LD0LF_1RE0LC_1RD0LA_1RG0RC_0RG1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5614_18 : ~halts (TM_from_str "1RB0RE_0LC---_1LD1LC_0RA0LF_1RD0LC_1LG0RF_1RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC---_1RD1RC_0LA0RF_1LD0RC_1RG0LF_1LA0RA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5614_19 : ~halts (TM_from_str "1RB0RE_0RC---_1LD1RC_0LA1LF_0RF1LG_1LB0LE_1LE1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC---_1RD1LC_0RA1RF_0LF1RG_1RB0RE_1RE1RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5614_20 : ~halts (TM_from_str "1RB0RE_0RC0RC_1LD1LF_0RA---_0RF1RE_1LG0LF_1LC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0LC_1RD1RF_0LA---_0LF1LE_1RG0RF_1RC0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5614_21 : ~halts (TM_from_str "1RB0RE_1LC0RF_---1LD_1LE1LG_0RA0LF_1RA0LD_0RC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LF_---1RD_1RE1RG_0LA0RF_1LA0RD_0LC0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5614_22 : ~halts (TM_from_str "1RB0RE_1LC1RA_0RD0LD_0LE1LF_1LA0RA_1LG0LC_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LA_0LD0RD_0RE1RF_1RA0LA_1RG0RC_1RE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5614_23 : ~halts (TM_from_str "1RB0RE_1LC1RA_1LE0LD_1LE0LF_1LA0RE_---1LG_1LC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LA_1RE0RD_1RE0RF_1RA0LE_---1RG_1RC0RC") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5614_24 : ~halts (TM_from_str "1RB0RE_1LC1RA_1LE0RD_---1LC_0RA1LF_0LG1LC_0LC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LA_1RE0LD_---1RC_0LA1RF_0RG1RC_0RC1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
