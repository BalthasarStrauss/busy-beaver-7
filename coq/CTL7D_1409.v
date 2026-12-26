(* CTL7D_1409.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1409) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1409_00 : ~halts (TM_from_str "1RB1LE_0RC0RD_1LA1LA_1RE1RF_1LA0LC_0RG1RB_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LD_1RA1RA_1LE1LF_1RA0RC_0LG1LB_---0LE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1409_01 : ~halts (TM_from_str "1RB1LE_0RC0RF_1LD0LC_1LA1RD_0RC1LG_---1RB_1LD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LF_1RD0RC_1RA1LD_0LC1RG_---1LB_1RD0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1409_02 : ~halts (TM_from_str "1RB1LE_0RC0RF_1LD1RB_1LD1LE_0LA1LG_0RD0LA_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LF_1RD1LB_1RD1RE_0RA1RG_0LD0RA_0RF---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1409_03 : ~halts (TM_from_str "1RB1LE_0RC0RG_1LD0RE_0LA1RB_1RD0LF_1LD0LF_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LG_1RD0LE_0RA1LB_1LD0RF_1RD0RF_0RE---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1409_04 : ~halts (TM_from_str "1RB1LE_0RC0RG_1LD1RB_1RE0LG_---1RF_1LG0RC_0LA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LG_1RD1LB_1LE0RG_---1LF_1RG0LC_0RA1RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1409_05 : ~halts (TM_from_str "1RB1LE_0RC0RG_1RD---_0RE0LD_1LF1RG_1LA0LD_1RB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LG_1LD---_0LE0RD_1RF1LG_1RA0RD_1LB0LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1409_06 : ~halts (TM_from_str "1RB1LE_0RC1LA_1LD0RF_1LB0LD_0LF1LG_1RB0LA_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1RA_1RD0LF_1RB0RD_0RF1RG_1LB0RA_1RD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1409_07 : ~halts (TM_from_str "1RB1LE_0RC1LC_0RD0LA_1LD0RE_1LG1RF_1RB0LB_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1RC_0LD0RA_1RD0LE_1RG1LF_1LB0RB_1RF---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1409_08 : ~halts (TM_from_str "1RB1LE_0RC1LE_1RD1LF_1LA0LB_0LD0RF_---1RG_1RC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1RE_1LD1RF_1RA0RB_0RD0LF_---1LG_1LC1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1409_09 : ~halts (TM_from_str "1RB1LE_0RC1LF_1RD0LE_1RE0RD_0LB0LG_1RF1LA_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1RF_1LD0RE_1LE0LD_0RB0RG_1LF1RA_---1RB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1409_10 : ~halts (TM_from_str "1RB1LE_0RC1RB_1LD0RB_1LA1LD_1LF0LG_0LC1LF_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LB_1RD0LB_1RA1RD_1RF0RG_0RC1RF_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1409_11 : ~halts (TM_from_str "1RB1LE_0RC1RB_1LD0RE_1LA---_1LF0RG_0LG0RB_1LC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LB_1RD0LE_1RA---_1RF0LG_0RG0LB_1RC0RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1409_12 : ~halts (TM_from_str "1RB1LE_0RC1RB_1LD1RB_1LA1LD_0LD0LF_0LG0RF_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LB_1RD1LB_1RA1RD_0RD0RF_0RG0LF_0RA---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1409_13 : ~halts (TM_from_str "1RB1LE_0RC1RB_1LD1RC_0LA1LF_1LA1LA_1LC1LG_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LB_1RD1LC_0RA1RF_1RA1RA_1RC1RG_---0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1409_14 : ~halts (TM_from_str "1RB1LE_0RC1RF_1LD1RG_0LA1LE_0RF0RA_1RA0LC_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LF_1RD1LG_0RA1RE_0LF0LA_1LA0RC_0LE---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1409_15 : ~halts (TM_from_str "1RB1LE_0RC1RF_1RD1RB_1LA---_0LA0LG_1LA0RC_1RF0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LF_1LD1LB_1RA---_0RA0RG_1RA0LC_1LF0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1409_16 : ~halts (TM_from_str "1RB1LE_0RC1RG_0RD1LE_1LE---_1LF1LF_1LG0LD_1LA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LG_0LD1RE_1RE---_1RF1RF_1RG0RD_1RA0LB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1409_17 : ~halts (TM_from_str "1RB1LE_0RC1RG_1LD1RF_1LE1RB_1RD0LA_0LE0RE_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LG_1RD1LF_1RE1LB_1LD0RA_0RE0LE_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1409_18 : ~halts (TM_from_str "1RB1LE_1LC0LD_---1LD_1RA0LA_0LB1RF_0RG0RE_1RE0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0RD_---1RD_1LA0RA_0RB1LF_0LG0LE_1LE0LD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1409_19 : ~halts (TM_from_str "1RB1LE_1LC0RA_1LA1LD_0LC0LF_0LD0LG_0RC0LC_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LA_1RA1RD_0RC0RF_0RD0RG_0LC0RC_---0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1409_20 : ~halts (TM_from_str "1RB1LE_1LC0RD_0RD0LC_1LA1RD_0LA1LF_1LG0RA_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LD_0LD0RC_1RA1LD_0RA1RF_1RG0LA_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1409_21 : ~halts (TM_from_str "1RB1LE_1LC0RE_1LE1LD_0RB1LG_0LF1LE_1RD0LD_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LE_1RE1RD_0LB1RG_0RF1RE_1LD0RD_---0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1409_22 : ~halts (TM_from_str "1RB1LE_1LC0RF_---1LD_0LE0LE_1LA1LG_1RE1RB_0LC1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LF_---1RD_0RE0RE_1RA1RG_1LE1LB_0RC1LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1409_23 : ~halts (TM_from_str "1RB1LE_1LC0RG_0LF0LD_1RE1LA_1RF1RC_---1RB_1LB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LG_0RF0RD_1LE1RA_1LF1LC_---1LB_1RB0LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1409_24 : ~halts (TM_from_str "1RB1LE_1LC1LE_1LA0RD_1RC1LD_0LF0LG_---0RC_1LD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1RE_1RA0LD_1LC1RD_0RF0RG_---0LC_1RD0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
