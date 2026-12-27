(* CTL7D_4449.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4449) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4449_00 : ~halts (TM_from_str "1RB0RB_0LC1LE_1RD0LC_1LA0LE_0LF1LC_1RG---_0RG0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0RC1RE_1LD0RC_1RA0RE_0RF1RC_1LG---_0LG0LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4449_01 : ~halts (TM_from_str "1RB0RC_1LC1RG_0RF0LD_1LE1RB_1RA0LE_---1RD_1RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LG_0LF0RD_1RE1LB_1LA0RE_---1LD_1LA1LF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4449_02 : ~halts (TM_from_str "1RB0RE_0LC1RC_0RD1LA_0LB0RG_0LF1LE_1RG0LE_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC1LC_0LD1RA_0RB0LG_0RF1RE_1LG0RE_0LA---") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4449_03 : ~halts (TM_from_str "1RB0RE_0LC1RC_1LD0LB_1RE0LG_0RE0RF_1RA---_0LG1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC1LC_1RD0RB_1LE0RG_0LE0LF_1LA---_0RG1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4449_04 : ~halts (TM_from_str "1RB0RG_1LC1RA_0RB0LD_0LE0LC_1RF0RG_1RB---_0RF0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LA_0LB0RD_0RE0RC_1LF0LG_1LB---_0LF0LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4449_05 : ~halts (TM_from_str "1RB1LB_0RC0RB_1RD0RD_1LA0LE_1LE0LF_1LG---_0LA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0LB_1LD0LD_1RA0RE_1RE0RF_1RG---_0RA1RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4449_06 : ~halts (TM_from_str "1RB1LB_1RC1LC_1LD0RD_1RG0LE_0RC1LF_0LA1LF_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC1RC_1RD0LD_1LG0RE_0LC1RF_0RA1RF_---1LC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4449_07 : ~halts (TM_from_str "1RB1LB_1RC1LC_1LD0RF_1RB0LE_0LA1LE_1RG0LD_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC1RC_1RD0LF_1LB0RE_0RA1RE_1LG0RD_---1LC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4449_08 : ~halts (TM_from_str "1RB1LD_1LC0LA_1LA0LC_1RE0LG_1RA1RF_0RF1RC_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0RA_1RA0RC_1LE0RG_1LA1LF_0LF1LC_---0RD") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4449_09 : ~halts (TM_from_str "1RB1LD_1RC---_1LA0LA_0LE0LD_0RF1RG_1RF0RG_1LE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC---_1RA0RA_0RE0RD_0LF1LG_1LF0LG_1RE1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4449_10 : ~halts (TM_from_str "1RB1LD_1RC---_1LA0LA_1LE0LD_0RF1RG_1RF0LE_0RG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC---_1RA0RA_1RE0RD_0LF1LG_1LF0RE_0LG1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4449_11 : ~halts (TM_from_str "1RB1LD_1RC0RF_1LA0RE_1LE0LD_0RE1RB_0LG---_1RG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LF_1RA0LE_1RE0RD_0LE1LB_0RG---_1LG0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4449_12 : ~halts (TM_from_str "1RB1LE_0RC0LA_1LD1RF_0LD1LA_0LA0LG_0RF0RB_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0RA_1RD1LF_0RD1RA_0RA0RG_0LF0LB_0RE---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4449_13 : ~halts (TM_from_str "1RB1LE_0RC1LD_1LA1RF_0LE1LA_1LB---_1RG0RF_1LB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1RD_1RA1LF_0RE1RA_1RB---_1LG0LF_1RB0RD") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4449_14 : ~halts (TM_from_str "1RB1LE_0RC1RD_1RD1RF_1LA1RE_0LB0LA_0RG0LE_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LD_1LD1LF_1RA1LE_0RB0RA_0LG0RE_---0RB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4449_15 : ~halts (TM_from_str "1RB1LE_1RC1LE_0RD1RE_0RE---_1LA0LF_0LG0RB_1RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1RE_0LD1LE_0LE---_1RA0RF_0RG0LB_1LA0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4449_16 : ~halts (TM_from_str "1RB1LF_1LC0RD_0LB1LA_0RB1RE_1RD0LG_---1LB_0RD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LD_0RB1RA_0LB1LE_1LD0RG_---1RB_0LD1RG") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4449_17 : ~halts (TM_from_str "1RB1LG_0RC0RB_1RD1RF_1LE---_0LA1LD_0RB0LA_1LG0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0LB_1LD1LF_1RE---_0RA1RD_0LB0RA_1RG0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4449_18 : ~halts (TM_from_str "1RB1LG_0RC1RF_1LD0LE_0LE1LA_0RA1LC_1LE1RB_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1LF_1RD0RE_0RE1RA_0LA1RC_1RE1LB_---0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4449_19 : ~halts (TM_from_str "1RB1LG_1RC0LD_1LD0RF_0LA0LE_1LA0LC_0RF1RC_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0RD_1RD0LF_0RA0RE_1RA0RC_0LF1LC_---0LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4449_20 : ~halts (TM_from_str "1RB1LG_1RC0RB_1RD0LG_0LE0RF_0RA1LD_---0LD_1LE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0LB_1LD0RG_0RE0LF_0LA1RD_---0RD_1RE1RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4449_21 : ~halts (TM_from_str "1RB1RA_0RC---_1RD0RG_0LD1RE_1LF0LF_0LA1LE_1LB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC---_1LD0LG_0RD1LE_1RF0RF_0RA1RE_1RB0RF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4449_22 : ~halts (TM_from_str "1RB1RA_0RC0LD_1LA0RF_0LA1LE_0LG1LD_1RC1RA_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0RD_1RA0LF_0RA1RE_0RG1RD_1LC1LA_1RD---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4449_23 : ~halts (TM_from_str "1RB1RA_1LC1RE_0RF1LD_1LE0LC_1LF0RE_1RA1LG_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LE_0LF1RD_1RE0RC_1RF0LE_1LA1RG_---1RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4449_24 : ~halts (TM_from_str "1RB1RA_1RC0RB_1LD1LC_0RA0LE_1LB1LF_0RB0LG_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LB_1RD1RC_0LA0RE_1RB1RF_0LB0RG_---1RD") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
