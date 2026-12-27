(* CTL7D_5554.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5554) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5554_00 : ~halts (TM_from_str "1RB1RA_1RC0LD_1LD0RA_0RC0LE_0LD0LF_1LB0LG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0RD_1RD0LA_0LC0RE_0RD0RF_1RB0RG_0LC---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5554_01 : ~halts (TM_from_str "1RB1RB_0RC1LC_1LD1RC_0LE1LF_---0RA_1RE1LG_1LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_0LC1RC_1RD1LC_0RE1RF_---0LA_1LE1RG_1RA0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5554_02 : ~halts (TM_from_str "1RB1RB_1LC0LC_0RD1LB_0RE1RD_1RF0LD_1RA0RG_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC0RC_0LD1RB_0LE1LD_1LF0RD_1LA0LG_---1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5554_03 : ~halts (TM_from_str "1RB1RB_1LC0LD_1LF0RB_0RE1LG_0RC1RE_1LD1LA_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC0RD_1RF0LB_0LE1RG_0LC1LE_1RD1RA_---0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5554_04 : ~halts (TM_from_str "1RB1RB_1LC0RB_0LD0LC_1LE1RF_1LF0RE_1RB1LG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC0LB_0RD0RC_1RE1LF_1RF0LE_1LB1RG_0RA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5554_05 : ~halts (TM_from_str "1RB1RB_1LC0RB_1LE1LD_1RB1LG_0LC1LF_1RF0RA_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC0LB_1RE1RD_1LB1RG_0RC1RF_1LF0LA_---1RD") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5554_06 : ~halts (TM_from_str "1RB1RB_1RC0LF_1LD0RA_0LA0LE_0RE1LB_0RG1LG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC0RF_1RD0LA_0RA0RE_0LE1RB_0LG1RG_0RD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5554_07 : ~halts (TM_from_str "1RB1RC_0RC---_1RD1RG_1LE0LF_0LF0LD_0RB0LG_1RA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC---_1LD1LG_1RE0RF_0RF0RD_0LB0RG_1LA1RE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5554_08 : ~halts (TM_from_str "1RB1RC_1LC0RA_1RA0LD_1LE1LF_1RC1LG_0RA1LD_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LA_1LA0RD_1RE1RF_1LC1RG_0LA1RD_---1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5554_09 : ~halts (TM_from_str "1RB1RD_0LC0RE_0RD1LC_1RE0LC_0LF1RA_---1LG_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0RC0LE_0LD1RC_1LE0RC_0RF1LA_---1RG_1RA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5554_10 : ~halts (TM_from_str "1RB1RD_0LC1RG_1RD1LD_1RA0LE_---0LF_0LD0LG_0RC1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0RC1LG_1LD1RD_1LA0RE_---0RF_0RD0RG_0LC1RD") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5554_11 : ~halts (TM_from_str "1RB1RD_0RC0LE_0LD1RA_1LB---_0LF1LF_0LG0LA_0RG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC0RE_0RD1LA_1RB---_0RF1RF_0RG0RA_0LG1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5554_12 : ~halts (TM_from_str "1RB1RD_1LC0RD_1LE1RB_1LB0RB_1LF0RD_0LG1RA_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LD_1RE1LB_1RB0LB_1RF0LD_0RG1LA_0RC---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5554_13 : ~halts (TM_from_str "1RB1RD_1LC0RD_1LG1LA_1RA0LE_0RD0LF_1LB0RC_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LD_1RG1RA_1LA0RE_0LD0RF_1RB0LC_1RE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5554_14 : ~halts (TM_from_str "1RB1RD_1RC---_0LC1LD_0RE1LE_0RF0RG_0RG1RA_1LC1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC---_0RC1RD_0LE1RE_0LF0LG_0LG1LA_1RC1LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5554_15 : ~halts (TM_from_str "1RB1RD_1RC0RD_1LA---_1LF0RE_1LD0RB_1LE0LG_0LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0LD_1RA---_1RF0LE_1RD0LB_1RE0RG_0RG1LA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5554_16 : ~halts (TM_from_str "1RB1RD_1RC0RG_0LD---_1RB1LE_1LA0LF_0RD1LD_1RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0LG_0RD---_1LB1RE_1RA0RF_0LD1RD_1LA0RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5554_17 : ~halts (TM_from_str "1RB1RD_1RC1LG_1LD1LF_1LE1RA_0RA0LC_---0LG_1LA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1RG_1RD1RF_1RE1LA_0LA0RC_---0RG_1RA0LA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5554_18 : ~halts (TM_from_str "1RB1RE_0LB1RC_1RD---_0RE0RF_1LB0RD_1LG1LA_0LF0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RB1LC_1LD---_0LE0LF_1RB0LD_1RG1RA_0RF0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5554_19 : ~halts (TM_from_str "1RB1RE_0LC0LG_1RD1LB_1RA1RF_0RF1LE_1RD0LE_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC0RG_1LD1RB_1LA1LF_0LF1RE_1LD0RE_---1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5554_20 : ~halts (TM_from_str "1RB1RE_0LC1LE_0LD1LD_0LE1LB_0LF0RA_1RF1RG_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC1RE_0RD1RD_0RE1RB_0RF0LA_1LF1LG_1LB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5554_21 : ~halts (TM_from_str "1RB1RE_0RC0RE_1LD0RD_0LA1RF_0LF---_0RB0LG_1LF1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0LE_1RD0LD_0RA1LF_0RF---_0LB0RG_1RF1RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5554_22 : ~halts (TM_from_str "1RB1RE_0RC0RG_0LD---_1LA0LF_1RB1LD_0RA1LE_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0LG_0RD---_1RA0RF_1LB1RD_0LA1RE_1LA0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5554_23 : ~halts (TM_from_str "1RB1RE_0RC0RG_1RD0RA_1LE0LD_1RC1LF_1LA1RD_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0LG_1LD0LA_1RE0RD_1LC1RF_1RA1LD_---1RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5554_24 : ~halts (TM_from_str "1RB1RE_1LC0LF_1RD0LB_0RE1LD_1RA0LD_0LG0RE_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RF_1LD0RB_0LE1RD_1LA0RD_0RG0LE_---1LB") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
