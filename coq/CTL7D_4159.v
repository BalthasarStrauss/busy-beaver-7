(* CTL7D_4159.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4159) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4159_00 : ~halts (TM_from_str "1RB0LC_1RC0RA_1LA0LD_1LC0RE_0RF---_1RG1RD_0LB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LA_1RA0RD_1RC0LE_0LF---_1LG1LD_0RB1RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4159_01 : ~halts (TM_from_str "1RB0LC_1RC0RC_0RD1LA_1LE0LA_1LF0RD_1RB0LG_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LC_0LD1RA_1RE0RA_1RF0LD_1LB0RG_---1RD") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4159_02 : ~halts (TM_from_str "1RB0LC_1RC1RA_1LD1RF_1LA1LE_0RA0LA_1RE0RG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LA_1RD1LF_1RA1RE_0LA0RA_1LE0LG_0LD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4159_03 : ~halts (TM_from_str "1RB0LC_1RC1RF_1LD0LG_1RE0LE_1LA0RD_0RG---_0LB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LF_1RD0RG_1LE0RE_1RA0LD_0LG---_0RB1RA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4159_04 : ~halts (TM_from_str "1RB0LC_1RC1RF_1LD1RC_1RG1LE_0LD1LA_0RC0RB_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LF_1RD1LC_1LG1RE_0RD1RA_0LC0LB_---1LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4159_05 : ~halts (TM_from_str "1RB0LC_1RC1RF_1RD1LG_0LE0RB_1LC1LE_1LA1RA_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LF_1LD1RG_0RE0LB_1RC1RE_1RA1LA_---0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4159_06 : ~halts (TM_from_str "1RB0LC_1RC1RG_0LD1LC_1RE1LD_0RF1RE_1LB1RA_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LG_0RD1RC_1LE1RD_0LF1LE_1RB1LA_---1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4159_07 : ~halts (TM_from_str "1RB0LC_1RC1RG_1LD1LA_---0LE_1LA0RF_0LB1RA_0RF0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LG_1RD1RA_---0RE_1RA0LF_0RB1LA_0LF0LE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4159_08 : ~halts (TM_from_str "1RB0LD_0LC---_0LD1LC_1RE0LG_0LF1LC_1LD1RG_0RF1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC---_0RD1RC_1LE0RG_0RF1RC_1RD1LG_0LF1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4159_09 : ~halts (TM_from_str "1RB0LD_0LC0LA_0LF1LD_1RE0LA_1RG0RF_1RE0RB_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC0RA_0RF1RD_1LE0RA_1LG0LF_1LE0LB_1RC---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4159_10 : ~halts (TM_from_str "1RB0LD_0LC0RA_1RE1LD_1LE1RF_1LF0RC_1RG0LE_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC0LA_1LE1RD_1RE1LF_1RF0LC_1LG0RE_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4159_11 : ~halts (TM_from_str "1RB0LD_0RC---_1LD0RG_0LE1LA_1RA1LF_0LG1LG_0LD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC---_1RD0LG_0RE1RA_1LA1RF_0RG1RG_0RD0RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4159_12 : ~halts (TM_from_str "1RB0LD_0RC0LB_1RD1RF_1LB1LE_1LB1LE_---0RG_1RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0RB_1LD1LF_1RB1RE_1RB1RE_---0LG_1LA1LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4159_13 : ~halts (TM_from_str "1RB0LD_0RC0LG_1RD1RD_1RE1LG_1LF1LB_0LA1LF_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0RG_1LD1LD_1LE1RG_1RF1RB_0RA1RF_---0LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4159_14 : ~halts (TM_from_str "1RB0LD_0RC0RB_1LD0RA_1LE1LF_0LA1LE_1LG0LG_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LB_1RD0LA_1RE1RF_0RA1RE_1RG0RG_1RE---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4159_15 : ~halts (TM_from_str "1RB0LD_0RC0RC_1LB1RD_1RE1LG_1LF1RB_0LA1LF_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LC_1RB1LD_1LE1RG_1RF1LB_0RA1RF_---0LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4159_16 : ~halts (TM_from_str "1RB0LD_0RC0RF_1LC0RA_1LE---_0LA1LF_1LG1RB_1LE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LF_1RC0LA_1RE---_0RA1RF_1RG1LB_1RE0RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4159_17 : ~halts (TM_from_str "1RB0LD_0RC0RF_1LC0RA_1LE0LD_0LA1LG_1LD1RB_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LF_1RC0LA_1RE0RD_0RA1RG_1RD1LB_1RD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4159_18 : ~halts (TM_from_str "1RB0LD_0RC0RF_1RD0LB_1RE1LG_1LF1LC_1RD1LF_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LF_1LD0RB_1LE1RG_1RF1RC_1LD1RF_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4159_19 : ~halts (TM_from_str "1RB0LD_0RC0RG_1LD---_1LE0LB_0RA1RF_1LA1LF_1RE1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LG_1RD---_1RE0RB_0LA1LF_1RA1RF_1LE1LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4159_20 : ~halts (TM_from_str "1RB0LD_0RC0RG_1LD0LG_1LE---_1RB1LF_0LE1RC_0RE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LG_1RD0RG_1RE---_1LB1RF_0RE1LC_0LE0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4159_21 : ~halts (TM_from_str "1RB0LD_0RC1LB_1LD1RE_1LA0LA_0RG0RF_1RB0LA_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1RB_1RD1LE_1RA0RA_0LG0LF_1LB0RA_0LF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4159_22 : ~halts (TM_from_str "1RB0LD_0RC1LB_1LD1RE_1LA0LA_0RG0RF_1RB0LF_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1RB_1RD1LE_1RA0RA_0LG0LF_1LB0RF_0RB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4159_23 : ~halts (TM_from_str "1RB0LD_0RC1LE_1RD0LA_1LA0RB_1RB0LF_1LG0RA_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1RE_1LD0RA_1RA0LB_1LB0RF_1RG0LA_0RA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4159_24 : ~halts (TM_from_str "1RB0LD_0RC1RB_1RD0LB_1RE1LG_1LF1LC_0LA1LF_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LB_1LD0RB_1LE1RG_1RF1RC_0RA1RF_---0LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
