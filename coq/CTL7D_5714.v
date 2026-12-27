(* CTL7D_5714.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5714) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5714_00 : ~halts (TM_from_str "1RB0LD_1LC1RG_---0LD_1LE0LF_1RA0LB_0RE1LD_0RD1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1LG_---0RD_1RE0RF_1LA0RB_0LE1RD_0LD1LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5714_01 : ~halts (TM_from_str "1RB0LD_1RC---_1LA0RE_0RD1LE_0LA0LF_0RB1LG_1LA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC---_1RA0LE_0LD1RE_0RA0RF_0LB1RG_1RA1RE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5714_02 : ~halts (TM_from_str "1RB0LD_1RC0LA_1LD1LA_0RE0LC_1RF0RG_0RA1RE_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0RA_1RD1RA_0LE0RC_1LF0LG_0LA1LE_1RF---") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5714_03 : ~halts (TM_from_str "1RB0LD_1RC0LE_1LA1RF_0LA0LC_0RF0RE_0RG1RC_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0RE_1RA1LF_0RA0RC_0LF0LE_0LG1LC_1LC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5714_04 : ~halts (TM_from_str "1RB0LD_1RC0LF_1LA0RC_1LB1LE_1LC0LG_0LA0RB_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0RF_1RA0LC_1RB1RE_1RC0RG_0RA0LB_1LF---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5714_05 : ~halts (TM_from_str "1RB0LD_1RC0LF_1LA0RC_1LE1LE_0RC0LG_0LA0RB_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0RF_1RA0LC_1RE1RE_0LC0RG_0RA0LB_1RB---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5714_06 : ~halts (TM_from_str "1RB0LD_1RC0LG_1LA1RB_0LE0LD_1RE0LF_0RF0RA_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0RG_1RA1LB_0RE0RD_1LE0RF_0LF0LA_---1RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5714_07 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LD1RC_0LE1LA_0RA0LF_0RE1LG_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LB_1RD1LC_0RE1RA_0LA0RF_0LE1RG_1RD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5714_08 : ~halts (TM_from_str "1RB0LD_1RC0RE_0LA---_1LA1LD_0RF1LE_1RG0LE_0RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LE_0RA---_1RA1RD_0LF1RE_1LG0RE_0LA1LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5714_09 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA---_0LD1RA_1LE0RF_---0RG_1LA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LE_1RA---_0RD1LA_1RE0LF_---0LG_1RA0LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5714_10 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LD1RA_1LE0LA_0LF0RD_0RA0RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LF_1RD1LA_1RE0RA_0RF0LD_0LA0LG_0LA---") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5714_11 : ~halts (TM_from_str "1RB0LD_1RC0RG_0LD---_1LD0RE_1LE0LF_1RG1LA_0RB1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LG_0RD---_1RD0LE_1RE0RF_1LG1RA_0LB1LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5714_12 : ~halts (TM_from_str "1RB0LD_1RC1RA_1LA---_0RA1LE_0LC1LF_0LG1LA_1RD0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LA_1RA---_0LA1RE_0RC1RF_0RG1RA_1LD0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5714_13 : ~halts (TM_from_str "1RB0LD_1RC1RA_1LA1LF_1LG1LE_1RC1LD_---0RB_1RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LA_1RA1RF_1RG1RE_1LC1RD_---0LB_1LA0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5714_14 : ~halts (TM_from_str "1RB0LD_1RC1RG_1LA0RB_1LF0RE_0RC---_0LA0LF_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LG_1RA0LB_1RF0LE_0LC---_0RA0RF_0RF---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5714_15 : ~halts (TM_from_str "1RB0LE_0LC0LF_1RD1LB_1LE1RG_1LC1LA_---0RC_1RC1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC0RF_1LD1RB_1RE1LG_1RC1RA_---0LC_1LC1LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5714_16 : ~halts (TM_from_str "1RB0LE_0LC0RA_1LF1RD_0RE---_0LF1LF_0RB0LG_1LA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC0LA_1RF1LD_0LE---_0RF1RF_0LB0RG_1RA1RC") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5714_17 : ~halts (TM_from_str "1RB0LE_0LC0RF_1LA1LD_1LE0RE_0RB0LC_1RD1RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC0LF_1RA1RD_1RE0LE_0LB0RC_1LD1LG_1LA---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5714_18 : ~halts (TM_from_str "1RB0LE_0LC1RF_1LG0RD_0RE---_1LA0RF_0RB1RC_0LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC1LF_1RG0LD_0LE---_1RA0LF_0LB1LC_0RA0RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5714_19 : ~halts (TM_from_str "1RB0LE_0RC---_0RD1RC_1LE1RA_1LF0RA_1LC0LG_0LF0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC---_0LD1LC_1RE1LA_1RF0LA_1RC0RG_0RF0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5714_20 : ~halts (TM_from_str "1RB0LE_0RC---_1LD0LF_0LA1RA_1LF1LD_0RG0LE_0RD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC---_1RD0RF_0RA1LA_1RF1RD_0LG0RE_0LD0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5714_21 : ~halts (TM_from_str "1RB0LE_0RC---_1LD0RD_0LA1RA_1LF1LD_0RG0LE_0RB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC---_1RD0LD_0RA1LA_1RF1RD_0LG0RE_0LB0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5714_22 : ~halts (TM_from_str "1RB0LE_0RC0LD_1LD1RC_1RE0RG_1LF1LE_1LA---_0RC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0RD_1RD1LC_1LE0LG_1RF1RE_1RA---_0LC0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5714_23 : ~halts (TM_from_str "1RB0LE_0RC0LD_1RD0RB_0LE1RA_1LF1LE_0RG1LA_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0RD_1LD0LB_0RE1LA_1RF1RE_0LG1RA_---0LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5714_24 : ~halts (TM_from_str "1RB0LE_0RC0RE_1LD0LA_1LA1LG_0RB1LF_0LD0LE_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LE_1RD0RA_1RA1RG_0LB1RF_0RD0RE_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
