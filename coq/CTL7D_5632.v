(* CTL7D_5632.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5632) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5632_00 : ~halts (TM_from_str "1RB0RD_0RC0LF_1RD1RC_1LE1RA_0LB1LF_1LG0LA_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC0RF_1LD1LC_1RE1LA_0RB1RF_1RG0RA_---1LC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5632_01 : ~halts (TM_from_str "1RB0RD_0RC0RB_0RD1RD_1LE0LF_0LE0RA_1LF1LG_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC0LB_0LD1LD_1RE0RF_0RE0LA_1RF1RG_1RA---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5632_02 : ~halts (TM_from_str "1RB0RD_1LC0RE_0LG0LD_0RE0LF_1RA1RE_0LB0LD_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LE_0RG0RD_0LE0RF_1LA1LE_0RB0RD_---0RA") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5632_03 : ~halts (TM_from_str "1RB0RD_1LC0RF_0LC1RA_0RE0RD_0RB0LF_0LG---_1LG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LF_0RC1LA_0LE0LD_0LB0RF_0RG---_1RG0LA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5632_04 : ~halts (TM_from_str "1RB0RD_1RC---_0RD1RF_1LE0LA_0LF---_0RB0LG_0LG0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC---_0LD1LF_1RE0RA_0RF---_0LB0RG_0RG0RD") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5632_05 : ~halts (TM_from_str "1RB0RD_1RC0LF_1LD0RA_0LA0LE_0RE1LB_0RF1LG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0RF_1RD0LA_0RA0RE_0LE1RB_0LF1RG_0RD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5632_06 : ~halts (TM_from_str "1RB0RD_1RC1LC_0LD---_1LE1RD_1RF1LF_0RA1LG_0LB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1RC_0RD---_1RE1LD_1LF1RF_0LA1RG_0RB0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5632_07 : ~halts (TM_from_str "1RB0RD_1RC1RA_1LD1LC_1RB1LE_0LF0LA_---1LG_1RE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1LA_1RD1RC_1LB1RE_0RF0RA_---1RG_1LE1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5632_08 : ~halts (TM_from_str "1RB0RE_0RC0RE_1LD---_0LD1RA_0RF0RG_1LG1RA_1LF0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0LE_1RD---_0RD1LA_0LF0LG_1RG1LA_1RF0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5632_09 : ~halts (TM_from_str "1RB0RE_0RC0RE_1LD1LB_0LD1RA_1LE0RF_0RG1RC_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0LE_1RD1RB_0RD1LA_1RE0LF_0LG1LC_0LB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5632_10 : ~halts (TM_from_str "1RB0RE_0RC0RF_1RD---_1LA0LA_1LE1LF_1LG0RB_0LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0LF_1LD---_1RA0RA_1RE1RF_1RG0LB_0RG1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5632_11 : ~halts (TM_from_str "1RB0RE_0RC1LB_1RD0LF_0LE1RC_0RE1LC_0LA1LG_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC1RB_1LD0RF_0RE1LC_0LE1RC_0RA1RG_---0RB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5632_12 : ~halts (TM_from_str "1RB0RE_1LC---_0LG1LD_1RA0LB_0RA0RF_1RA0RB_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC---_0RG1RD_1LA0RB_0LA0LF_1LA0LB_0RA1RG") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5632_13 : ~halts (TM_from_str "1RB0RE_1LC0RF_---1LD_0RE0LG_1RA0LF_1RD0LD_1LE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LF_---1RD_0LE0RG_1LA0RF_1LD0RD_1RE0RB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5632_14 : ~halts (TM_from_str "1RB0RE_1LC0RF_1LD0LB_0RA1LG_1LB1RE_1RA0LD_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LF_1RD0RB_0LA1RG_1RB1LE_1LA0RD_1LE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5632_15 : ~halts (TM_from_str "1RB0RE_1LC1LD_0RA1LD_0LB0RF_1RD---_0RG1LG_0LD1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RD_0LA1RD_0RB0LF_1LD---_0LG1RG_0RD1LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5632_16 : ~halts (TM_from_str "1RB0RE_1RC0LG_1RD1RA_1LD1RE_1RF1LE_---0LC_0RB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0RG_1LD1LA_1RD1LE_1LF1RE_---0RC_0LB1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5632_17 : ~halts (TM_from_str "1RB0RE_1RC0LG_1RD1RA_1LE0LC_0RF1LE_---1LC_0RB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0RG_1LD1LA_1RE0RC_0LF1RE_---1RC_0LB1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5632_18 : ~halts (TM_from_str "1RB0RE_1RC1LD_1LB0RE_0RA0LB_1RF0LA_---0RG_0LB1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1RD_1RB0LE_0LA0RB_1LF0RA_---0LG_0RB1LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5632_19 : ~halts (TM_from_str "1RB0RF_1LC0LB_1LF0LD_1LE0RF_0RA---_0RG1LB_0RB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RB_1RF0RD_1RE0LF_0LA---_0LG1RB_0LB1LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5632_20 : ~halts (TM_from_str "1RB0RF_1LC0LD_1RD1LB_1RA0LE_1LF0RC_1LG0LD_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RD_1LD1RB_1LA0RE_1RF0LC_1RG0RD_1LE---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5632_21 : ~halts (TM_from_str "1RB0RF_1LC0LF_1LD0LC_1LE0LG_1LF0LB_1RA0RF_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RF_1RD0RC_1RE0RG_1RF0RB_1LA0LF_0RB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5632_22 : ~halts (TM_from_str "1RB0RF_1LC1RA_1LE0LD_0RC1LG_1LF1LC_1LA0RF_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LA_1RE0RD_0LC1RG_1RF1RC_1RA0LF_---0RC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5632_23 : ~halts (TM_from_str "1RB0RF_1LC1RA_1RG0LD_1RA0LE_0RF1LF_1RD0RG_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LA_1LG0RD_1LA0RE_0LF1RF_1LD0LG_---0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5632_24 : ~halts (TM_from_str "1RB0RF_1LC1RE_1LE0LD_0LC0LB_0RA1LG_1LA0RE_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LE_1RE0RD_0RC0RB_0LA1RG_1RA0LE_---0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
