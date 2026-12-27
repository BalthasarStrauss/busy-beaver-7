(* CTL7D_4407.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4407) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4407_00 : ~halts (TM_from_str "1RB0LD_1RC1LC_1LA0RF_0LE1LD_1RB1LB_0RG0LE_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1RC_1RA0LF_0RE1RD_1LB1RB_0LG0RE_---1RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4407_01 : ~halts (TM_from_str "1RB0LE_0LC1RD_1LA0RD_0RB0RD_0LA1LF_1LE0LG_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC1LD_1RA0LD_0LB0LD_0RA1RF_1RE0RG_1LF---") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4407_02 : ~halts (TM_from_str "1RB0LE_0RC0LE_1RD---_1LE1RG_0LF1LF_1RA0LB_0RG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0RE_1LD---_1RE1LG_0RF1RF_1LA0RB_0LG0LB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4407_03 : ~halts (TM_from_str "1RB0LE_1LC1RC_1LA0RD_1RG1LA_0LF1LE_0RC1LG_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LC_1RA0LD_1LG1RA_0RF1RE_0LC1RG_---1RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4407_04 : ~halts (TM_from_str "1RB0LE_1LC1RG_0RG1LD_0RE---_0LE1LF_0LC0LF_1LA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LG_0LG1RD_0LE---_0RE1RF_0RC0RF_1RA0LB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4407_05 : ~halts (TM_from_str "1RB0LF_1LC0LF_1LD0LC_1LE0LG_1RE1RA_---0RE_0LD1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0RF_1RD0RC_1RE0RG_1LE1LA_---0LE_0RD1RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4407_06 : ~halts (TM_from_str "1RB0LF_1RC0RG_0LD0LE_1LE0LD_0LF1LA_1LB---_1LD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LG_0RD0RE_1RE0RD_0RF1RA_1RB---_1RD0LB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4407_07 : ~halts (TM_from_str "1RB0LG_1LC0LF_1LA0LD_1RE---_0RE0RB_0LD1LA_1RB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0RF_1RA0RD_1LE---_0LE0LB_0RD1RA_1LB0RA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4407_08 : ~halts (TM_from_str "1RB0LG_1LC1RF_0RF1RD_0LE0LD_0RF---_1LA0RB_0LG1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LF_0LF1LD_0RE0RD_0LF---_1RA0LB_0RG1RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4407_09 : ~halts (TM_from_str "1RB0LG_1RC0RD_1LD1LA_1LF0RE_0LA0RC_0LE1LG_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LD_1RD1RA_1RF0LE_0RA0LC_0RE1RG_1RD---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4407_10 : ~halts (TM_from_str "1RB0RA_0LC0LE_0RE1LD_1LB1LG_1RA0LF_0LC---_1RC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0RE_0LE1RD_1RB1RG_1LA0RF_0RC---_1LC1RB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4407_11 : ~halts (TM_from_str "1RB0RA_0LC0LG_0RG1LD_1RD1LE_1RC1LF_0LC---_1RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0RG_0LG1RD_1LD1RE_1LC1RF_0RC---_1LA0RF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4407_12 : ~halts (TM_from_str "1RB0RA_1RC0LE_1RD0LA_0LE0RF_0LF1LE_0RG1LA_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC0RE_1LD0RA_0RE0LF_0RF1RE_0LG1RA_1LC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4407_13 : ~halts (TM_from_str "1RB0RB_0RC0LG_1RD0RF_1LE0RC_1RA0LF_0LD0LB_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC0RG_1LD0LF_1RE0LC_1LA0RF_0RD0RB_1RF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4407_14 : ~halts (TM_from_str "1RB0RB_0RC1RG_1LD1LE_0LD1RC_1LF0LE_1RA---_1LA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC1LG_1RD1RE_0RD1LC_1RF0RE_1LA---_1RA0RA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4407_15 : ~halts (TM_from_str "1RB0RC_1LA1LE_1LB1LD_0LC1LD_0RA1RF_1RG0RE_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA1RE_1RB1RD_0RC1RD_0LA1LF_1LG0LE_---1RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4407_16 : ~halts (TM_from_str "1RB0RC_1RC0LB_1LD1RE_0LD1LB_0RF0RC_0RE1RG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC0RB_1RD1LE_0RD1RB_0LF0LC_0LE1LG_0RA---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4407_17 : ~halts (TM_from_str "1RB0RD_1LC1RG_0RG1RA_1LE---_0LE1LF_1LA0LF_0LA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LG_0LG1LA_1RE---_0RE1RF_1RA0RF_0RA0LB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4407_18 : ~halts (TM_from_str "1RB0RD_1RC0RB_1RD0LA_0LE1LB_1LE0LF_1LG1LF_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0LB_1LD0RA_0RE1RB_1RE0RF_1RG1RF_0LC---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4407_19 : ~halts (TM_from_str "1RB0RF_1LC0LE_0LF0LD_1RA0LG_---0RC_1RD0LB_0RF1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RE_0RF0RD_1LA0RG_---0LC_1LD0RB_0LF1RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4407_20 : ~halts (TM_from_str "1RB0RF_1LC0RC_1RA1LD_1RE0LC_0LA1RB_1LE0RG_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LC_1LA1RD_1LE0RC_0RA1LB_1RE0LG_---1RC") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4407_21 : ~halts (TM_from_str "1RB0RF_1LC1RA_0LG0LD_1RA0RE_0RF0LF_1RD1LC_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LA_0RG0RD_1LA0LE_0LF0RF_1LD1RC_0RE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4407_22 : ~halts (TM_from_str "1RB0RF_1LC1RA_1LG0LD_1RA0LE_0RF1LA_1RD0LB_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LA_1RG0RD_1LA0RE_0LF1RA_1LD0RB_1LC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4407_23 : ~halts (TM_from_str "1RB0RF_1RC0LG_1RD0LE_1RE---_1LF0RA_0LC0LG_1LF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0RG_1LD0RE_1LE---_1RF0LA_0RC0RG_1RF1RG") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4407_24 : ~halts (TM_from_str "1RB0RG_1LC0LB_1LF1RD_1LE0LC_0LE1LB_1RA---_0RG0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0RB_1RF1LD_1RE0RC_0RE1RB_1LA---_0LG0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
