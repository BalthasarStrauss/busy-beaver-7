(* CTL7D_1927.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1927) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1927_00 : ~halts (TM_from_str "1RB0LD_0RC0RE_1LD---_1LA0LA_1LF0LE_0RG1RF_1LD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LE_1RD---_1RA0RA_1RF0RE_0LG1LF_1RD1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1927_01 : ~halts (TM_from_str "1RB0LD_0RC0RE_1LD---_1LA0RG_0RF0RG_0LA1LA_0LF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LE_1RD---_1RA0LG_0LF0LG_0RA1RA_0RF0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1927_02 : ~halts (TM_from_str "1RB0LD_0RC0RE_1LD0RF_1LA0LA_1RB0LA_0RG1LA_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LE_1RD0LF_1RA0RA_1LB0RA_0LG1RA_0RB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1927_03 : ~halts (TM_from_str "1RB0LD_0RC0RE_1LD1RB_1LA1RG_0RF0LA_1RG1LA_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LE_1RD1LB_1RA1LG_0LF0RA_1LG1RA_0RE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1927_04 : ~halts (TM_from_str "1RB0LD_0RC0RE_1LD1RF_1LA0LA_1RB0LF_0RG0RE_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LE_1RD1LF_1RA0RA_1LB0RF_0LG0LE_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1927_05 : ~halts (TM_from_str "1RB0LD_0RC0RE_1LD1RG_1LA0LA_1RB0RF_0LD0LD_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LE_1RD1LG_1RA0RA_1LB0LF_0RD0RD_---0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1927_06 : ~halts (TM_from_str "1RB0LD_0RC0RF_1LD0RF_1LE0LF_1LA1LE_0LG1LA_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LF_1RD0LF_1RE0RF_1RA1RE_0RG1RA_0LB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1927_07 : ~halts (TM_from_str "1RB0LD_0RC0RF_1LD1LG_1LE0LF_1LA1LE_0LG1LA_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LF_1RD1RG_1RE0RF_1RA1RE_0RG1RA_0LB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1927_08 : ~halts (TM_from_str "1RB0LD_0RC1LF_0RD---_1RE0LG_0RF0RA_1LG1RE_1LD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1RF_0LD---_1LE0RG_0LF0LA_1RG1LE_1RD0RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1927_09 : ~halts (TM_from_str "1RB0LD_0RC1RB_1LD1RC_1LE1LF_---1RD_0LG0RG_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LB_1RD1LC_1RE1RF_---1LD_0RG0LG_1RA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1927_10 : ~halts (TM_from_str "1RB0LD_0RC1RB_1RD0LG_0LE0LF_1LA1LE_---0RC_0LC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LB_1LD0RG_0RE0RF_1RA1RE_---0LC_0RC0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1927_11 : ~halts (TM_from_str "1RB0LD_0RC1RB_1RD0RA_1LE0RG_1LA1LF_0RA1LE_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LB_1LD0LA_1RE0LG_1RA1RF_0LA1RE_0RD---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1927_12 : ~halts (TM_from_str "1RB0LD_0RC1RE_1LD---_1LA0LA_1LE0RF_0LG1RB_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LE_1RD---_1RA0RA_1RE0LF_0RG1LB_0LC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1927_13 : ~halts (TM_from_str "1RB0LD_0RC1RE_1LD0RA_1LA0LA_0LC1RF_0RC0RG_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LE_1RD0LA_1RA0RA_0RC1LF_0LC0LG_---0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1927_14 : ~halts (TM_from_str "1RB0LD_0RC1RE_1LD0RF_1LA0LA_0LC0RG_1RB---_0LG1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LE_1RD0LF_1RA0RA_0RC0LG_1LB---_0RG1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1927_15 : ~halts (TM_from_str "1RB0LD_0RC1RE_1LD0RF_1LA0LA_0LE1RF_0LG0LE_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LE_1RD0LF_1RA0RA_0RE1LF_0RG0RE_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1927_16 : ~halts (TM_from_str "1RB0LD_0RC1RE_1LD0RF_1LA0LA_1LC1RG_---1RB_0LB1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LE_1RD0LF_1RA0RA_1RC1LG_---1LB_0RB1RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1927_17 : ~halts (TM_from_str "1RB0LD_0RC1RE_1LD1RF_1LA0LA_0LF1RG_---0RA_0LB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LE_1RD1LF_1RA0RA_0RF1LG_---0LA_0RB0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1927_18 : ~halts (TM_from_str "1RB0LD_0RC1RE_1LD1RF_1LA0LA_1LF1LC_---0RG_1LD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LE_1RD1LF_1RA0RA_1RF1RC_---0LG_1RD1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1927_19 : ~halts (TM_from_str "1RB0LD_0RC1RE_1RD0LE_1LA1LG_1RF---_0RC0RA_0LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LE_1LD0RE_1RA1RG_1LF---_0LC0LA_0RD0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1927_20 : ~halts (TM_from_str "1RB0LD_0RC1RG_1RD1RF_1LE1LE_0LA0LE_1LG---_0RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LG_1LD1LF_1RE1RE_0RA0RE_1RG---_0LA0RG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1927_21 : ~halts (TM_from_str "1RB0LD_1LC0LF_1RG0LD_1RE0LE_0RB1LA_0RD---_1RE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0RF_1LG0RD_1LE0RE_0LB1RA_0LD---_1LE1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1927_22 : ~halts (TM_from_str "1RB0LD_1LC0RA_1RD1RC_1LE1RB_1LB0LF_1LB0LG_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LA_1LD1LC_1RE1LB_1RB0RF_1RB0RG_---0LC") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1927_23 : ~halts (TM_from_str "1RB0LD_1LC0RE_1LD1LC_1LA0LB_1RG0RF_---1RB_1LC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LE_1RD1RC_1RA0RB_1LG0LF_---1LB_1RC0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1927_24 : ~halts (TM_from_str "1RB0LD_1LC0RE_1LD1LD_1RB1LG_---1RF_0RB0RD_1RE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LE_1RD1RD_1LB1RG_---1LF_0LB0LD_1LE0RA") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
