(* CTL7D_4475.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4475) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4475_00 : ~halts (TM_from_str "1RB---_0RC0RB_1LD0RG_1LD1RE_0LA1LF_1LE0LF_1LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LB_1RD0LG_1RD1LE_0RA1RF_1RE0RF_1RA0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4475_01 : ~halts (TM_from_str "1RB---_0RC0RE_1LD0LG_0LD1RE_1LF0LF_0RB1LG_1LA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LE_1RD0RG_0RD1LE_1RF0RF_0LB1RG_1RA1LC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4475_02 : ~halts (TM_from_str "1RB---_1LC0LE_0LC1LD_1LE0LG_1LA1RF_0RF0RB_1LE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RE_0RC1RD_1RE0RG_1RA1LF_0LF0LB_1RE0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4475_03 : ~halts (TM_from_str "1RB---_1LC1RD_0RD0RC_1LE0RB_1LF0LG_1LA0LF_0LG1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LD_0LD0LC_1RE0LB_1RF0RG_1RA0RF_0RG1RF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4475_04 : ~halts (TM_from_str "1RB---_1LC1RD_0RD1RB_0LE0RB_1LF0RE_0LF1LG_0LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LD_0LD1LB_0RE0LB_1RF0LE_0RF1RG_0RA0RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4475_05 : ~halts (TM_from_str "1RB---_1RC0LD_1LD0RG_1LF1LE_1RB0RB_0LA0LF_0RG1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RD_1RD0LG_1RF1RE_1LB0LB_0RA0RF_0LG1LC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4475_06 : ~halts (TM_from_str "1RB---_1RC0RE_0RD1RE_1LE0LG_1LF0LE_0LG0LE_0RG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LE_0LD1LE_1RE0RG_1RF0RE_0RG0RE_0LG1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4475_07 : ~halts (TM_from_str "1RB0LA_0RC1RF_1LD0LE_0LC0RB_1LA---_1LD0RG_1LE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1LF_1RD0RE_0RC0LB_1RA---_1RD0LG_1RE0RD") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4475_08 : ~halts (TM_from_str "1RB0LA_1LC0LC_1LG0LD_1RE---_0RE1RF_1LB0LC_0RB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RC_1RG0RD_1LE---_0LE1LF_1RB0RC_0LB0RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4475_09 : ~halts (TM_from_str "1RB0LA_1LC0LE_1LD0RD_0RE1LE_0LF1LA_1RG---_0RG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RE_1RD0LD_0LE1RE_0RF1RA_1LG---_0LG0LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4475_10 : ~halts (TM_from_str "1RB0LA_1LC0LE_1RG1LD_0RB---_0RF1LA_1LE0LC_0RG1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RE_1LG1RD_0LB---_0LF1RA_1RE0RC_0LG1LF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4475_11 : ~halts (TM_from_str "1RB0LA_1LC0LF_1LA0LD_1RE---_0RE0RB_1LG1LA_1RG0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RF_1RA0RD_1LE---_0LE0LB_1RG1RA_1LG0LE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4475_12 : ~halts (TM_from_str "1RB0LA_1LC0LF_1RE0RD_---1LC_0RE1RF_1LB0LG_0LC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RF_1LE0LD_---1RC_0LE1LF_1RB0RG_0RC1RA") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4475_13 : ~halts (TM_from_str "1RB0LA_1LC0LG_1LA0LD_1RE---_0RE0RF_1LC0LG_0LD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RG_1RA0RD_1LE---_0LE0LF_1RC0RG_0RD1RA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4475_14 : ~halts (TM_from_str "1RB0LB_1LC1RE_0RD0LD_1LA1LD_0RF1RG_---1RB_1LC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LE_0LD0RD_1RA1RD_0LF1LG_---1LB_1RC1LB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4475_15 : ~halts (TM_from_str "1RB0LC_0LA1LD_1LA0LC_1LC0LE_0RE1RF_1RG---_0RD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RA1RD_1RA0RC_1RC0RE_0LE1LF_1LG---_0LD0LC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4475_16 : ~halts (TM_from_str "1RB0LC_1LC1LC_1LG0LD_1RE---_0RE1RF_1LA0LC_0RF0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1RC_1RG0RD_1LE---_0LE1LF_1RA0RC_0LF0RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4475_17 : ~halts (TM_from_str "1RB0LD_1LC0RB_0LE1LD_1LA1LD_0RA0LF_0LE0LG_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LB_0RE1RD_1RA1RD_0LA0RF_0RE0RG_0RB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4475_18 : ~halts (TM_from_str "1RB0LD_1RC0LG_1LA0RF_---1LE_0LF1RC_0RG0LB_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0RG_1RA0LF_---1RE_0RF1LC_0LG0RB_0RA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4475_19 : ~halts (TM_from_str "1RB0LD_1RC0RA_1LA1RB_1LG1LE_1LF0LF_1RB1LF_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LA_1RA1LB_1RG1RE_1RF0RF_1LB1RF_---0RC") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4475_20 : ~halts (TM_from_str "1RB0LD_1RC1LC_1LA0RF_0LE1LD_1RB1LG_1RG0LE_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1RC_1RA0LF_0RE1RD_1LB1RG_1LG0RE_---1RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4475_21 : ~halts (TM_from_str "1RB0LE_0RC1LF_1RD---_1LA0LF_0LE1LF_0LD1RG_0RG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1RF_1LD---_1RA0RF_0RE1RF_0RD1LG_0LG0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4475_22 : ~halts (TM_from_str "1RB0LF_1LC1LC_1LA0RD_1RE1LD_---1RC_0LG1LF_1RB1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1RC_1RA0LD_1LE1RD_---1LC_0RG1RF_1LB1RB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4475_23 : ~halts (TM_from_str "1RB0LF_1RC---_1RD0LF_1LE0RC_1LF1LE_1LC0LG_0LA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC---_1LD0RF_1RE0LC_1RF1RE_1RC0RG_0RA0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4475_24 : ~halts (TM_from_str "1RB0LG_0RC0RD_1LD1RB_1LE0LA_0RF0LD_0RD1RA_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LD_1RD1LB_1RE0RA_0LF0RD_0LD1LA_0RE---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
