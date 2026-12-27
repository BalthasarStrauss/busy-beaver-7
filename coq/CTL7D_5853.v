(* CTL7D_5853.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5853) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5853_00 : ~halts (TM_from_str "1RB0RE_0LC1RA_0LF1LD_0RB0LE_1LD1LC_0RE0LG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC1LA_0RF1RD_0LB0RE_1RD1RC_0LE0RG_0RA---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5853_01 : ~halts (TM_from_str "1RB0RE_0LC1RA_0LF1LD_0RB0LE_1LD1LC_0RE1LG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC1LA_0RF1RD_0LB0RE_1RD1RC_0LE1RG_0RC---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5853_02 : ~halts (TM_from_str "1RB0RE_0LC1RA_0LF1LD_1RE---_1LF0RF_1LG0RA_1LC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC1LA_0RF1RD_1LE---_1RF0LF_1RG0LA_1RC0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5853_03 : ~halts (TM_from_str "1RB0RE_0LC1RE_0LD1LC_0RA0LG_1RB1RF_---0RD_0LA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC1LE_0RD1RC_0LA0RG_1LB1LF_---0LD_0RA1RD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5853_04 : ~halts (TM_from_str "1RB0RE_0RC0LF_0RD0RB_1LD1LE_1RC---_1LF0LG_0LA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0RF_0LD0LB_1RD1RE_1LC---_1RF0RG_0RA0LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5853_05 : ~halts (TM_from_str "1RB0RE_0RC1LB_0LD1RG_1LE---_1RF1LE_0RA1RC_1RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC1RB_0RD1LG_1RE---_1LF1RE_0LA1LC_1LA0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5853_06 : ~halts (TM_from_str "1RB0RE_0RC1LE_1LD1RC_0LA1LG_0LF1LD_0RB---_1LB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC1RE_1RD1LC_0RA1RG_0RF1RD_0LB---_1RB0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5853_07 : ~halts (TM_from_str "1RB0RE_1LC0RA_1LD1LC_0RA0LF_1RF1RA_0LC0LG_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LA_1RD1RC_0LA0RF_1LF1LA_0RC0RG_1LD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5853_08 : ~halts (TM_from_str "1RB0RE_1LC0RD_0RG1LD_1LE0LC_1RF1LB_---0RA_1LC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LD_0LG1RD_1RE0RC_1LF1RB_---0LA_1RC1LG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5853_09 : ~halts (TM_from_str "1RB0RE_1RC0LG_0LD0LA_1LC1LE_1RF0LB_1LD0RF_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0RG_0RD0RA_1RC1RE_1LF0RB_1RD0LF_0RE---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5853_10 : ~halts (TM_from_str "1RB0RE_1RC0RA_0RD0RA_1LE0LF_0LF0LG_0RA0LE_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0LA_0LD0LA_1RE0RF_0RF0RG_0LA0RE_1RD---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5853_11 : ~halts (TM_from_str "1RB0RE_1RC0RA_1LD---_0LD1RA_1LF0RB_1LG0RE_1LE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0LA_1RD---_0RD1LA_1RF0LB_1RG0LE_1RE0RD") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5853_12 : ~halts (TM_from_str "1RB0RE_1RC0RD_1LD1RA_1LB1LE_1RF1LD_---0LG_0RC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0LD_1RD1LA_1RB1RE_1LF1RD_---0RG_0LC1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5853_13 : ~halts (TM_from_str "1RB0RE_1RC0RG_1LD0LC_1RA0LC_0RF---_0LA0RD_1RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0LG_1RD0RC_1LA0RC_0LF---_0RA0LD_1LA0RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5853_14 : ~halts (TM_from_str "1RB0RE_1RC1LB_0RD1RA_1LA0RB_---0LF_0LG1RD_0RF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1RB_0LD1LA_1RA0LB_---0RF_0RG1LD_0LF1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5853_15 : ~halts (TM_from_str "1RB0RF_0RC0LD_1RD---_1LD1LE_0LE1RA_0RG0RF_0RB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0RD_1LD---_1RD1RE_0RE1LA_0LG0LF_0LB1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5853_16 : ~halts (TM_from_str "1RB0RF_0RC0RE_1LD---_0LD1RA_1LE0RA_1LG0RB_1LG1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0LE_1RD---_0RD1LA_1RE0LA_1RG0LB_1RG1LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5853_17 : ~halts (TM_from_str "1RB0RF_0RC0RE_1LD0RF_0LD1RA_1LE0RA_1RG0RB_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0LE_1RD0LF_0RD1LA_1RE0LA_1LG0LB_1RC---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5853_18 : ~halts (TM_from_str "1RB0RF_1LC---_0RG1LD_0LE1LC_1RF1LD_1RG0LB_1RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC---_0LG1RD_0RE1RC_1LF1RD_1LG0RB_1LA0LF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5853_19 : ~halts (TM_from_str "1RB0RF_1LC0LB_0LD0LB_1RE1RG_1RA0RG_1LG1RD_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RB_0RD0RB_1LE1LG_1LA0LG_1RG1LD_0LF---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5853_20 : ~halts (TM_from_str "1RB0RF_1LC0LB_0LD0LB_1RE1RG_1RA0RG_1RD1RD_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RB_0RD0RB_1LE1LG_1LA0LG_1LD1LD_0LF---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5853_21 : ~halts (TM_from_str "1RB0RF_1LC0LE_0RG0LD_1LE0LC_1RA0RB_1RE---_0RF0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RE_0LG0RD_1RE0RC_1LA0LB_1LE---_0LF0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5853_22 : ~halts (TM_from_str "1RB0RF_1LC0LE_1RA1LD_0RB1LF_0RE1RA_1LG0LC_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RE_1LA1RD_0LB1RF_0LE1LA_1RG0RC_0LE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5853_23 : ~halts (TM_from_str "1RB0RF_1LC0RA_0RB1LD_1LE---_0LC0LG_1RE0LE_1LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LA_0LB1RD_1RE---_0RC0RG_1LE0RE_1RA0RG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5853_24 : ~halts (TM_from_str "1RB0RF_1LC0RA_1LE0LD_0RB0LC_1RA1LD_1RG0LG_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LA_1RE0RD_0LB0RC_1LA1RD_1LG0RG_1LE---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
