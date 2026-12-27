(* CTL7D_4732.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4732) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4732_00 : ~halts (TM_from_str "1RB0LD_1LC---_1LE0RD_1LF0RC_0LD0LG_1RC0LF_1RG1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC---_1RE0LD_1RF0LC_0RD0RG_1LC0RF_1LG1RA") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4732_01 : ~halts (TM_from_str "1RB0LD_1LC0RE_---0RD_1RE0LE_1RF1LA_0LG0RB_1LD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LE_---0LD_1LE0RE_1LF1RA_0RG0LB_1RD1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4732_02 : ~halts (TM_from_str "1RB0LD_1LC0RE_---1RA_1RE0LE_1RF1LA_0LG0RB_1LD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LE_---1LA_1LE0RE_1LF1RA_0RG0LB_1RD1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4732_03 : ~halts (TM_from_str "1RB0LD_1LC1RD_---1LA_0RF0LE_0RB1LE_0RG1LF_1LG1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1LD_---1RA_0LF0RE_0LB1RE_0LG1RF_1RG1RA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4732_04 : ~halts (TM_from_str "1RB0LD_1LC1RE_---0RA_1LE0LB_1RF1LG_1RD0RE_0LE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1LE_---0LA_1RE0RB_1LF1RG_1LD0LE_0RE0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4732_05 : ~halts (TM_from_str "1RB0LE_0RC0LG_1RD1RC_1LA1RC_0RB1LF_1LD0LA_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0RG_1LD1LC_1RA1LC_0LB1RF_1RD0RA_---0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4732_06 : ~halts (TM_from_str "1RB0LE_0RC0RA_1LD0RA_1LE0LG_1LG1LF_1LD---_0LA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LA_1RD0LA_1RE0RG_1RG1RF_1RD---_0RA1RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4732_07 : ~halts (TM_from_str "1RB0LE_0RC1RA_1LC0LD_0RA0LF_0LA1LE_---0RG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LA_1RC0RD_0LA0RF_0RA1RE_---0LG_0LC---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4732_08 : ~halts (TM_from_str "1RB0LE_0RC1RA_1LC1LD_1LE1LF_0RB1LE_0RG0RF_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LA_1RC1RD_1RE1RF_0LB1RE_0LG0LF_0RE---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4732_09 : ~halts (TM_from_str "1RB0LE_1LC0LB_1RF0LD_1RE---_0LE1LB_0RF1RG_1LA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0RB_1LF0RD_1LE---_0RE1RB_0LF1LG_1RA0LF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4732_10 : ~halts (TM_from_str "1RB0LE_1LC1RA_1LA0LD_1LB---_1LG0RF_1RE0LC_0RB1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LA_1RA0RD_1RB---_1RG0LF_1LE0RC_0LB1RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4732_11 : ~halts (TM_from_str "1RB0LE_1RC1LD_1RD0RE_1LA0RC_1LB1LF_0LD0LG_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1RD_1LD0LE_1RA0LC_1RB1RF_0RD0RG_0RB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4732_12 : ~halts (TM_from_str "1RB0LE_1RC1LD_1RD0RE_1LA0RC_1LB1LF_0LD1LG_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1RD_1LD0LE_1RA0LC_1RB1RF_0RD1RG_0RB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4732_13 : ~halts (TM_from_str "1RB0LE_1RC1LD_1RD0RE_1LA0RC_1LB1LF_0LD1LG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1RD_1LD0LE_1RA0LC_1RB1RF_0RD1RG_0RE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4732_14 : ~halts (TM_from_str "1RB0LE_1RC1LF_1RD1RG_0LE---_1LB1LA_1RG1LE_1RA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1RF_1LD1LG_0RE---_1RB1RA_1LG1RE_1LA0LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4732_15 : ~halts (TM_from_str "1RB0LF_0LC0RA_1LD0RB_1RE1LA_1LG1RA_1LA0LE_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0LA_1RD0LB_1LE1RA_1RG1LA_1RA0RE_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4732_16 : ~halts (TM_from_str "1RB0LF_0RC1RA_1LC0LD_0RE0LG_1LD1RB_0LA1LF_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LA_1RC0RD_0LE0RG_1RD1LB_0RA1RF_---0LB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4732_17 : ~halts (TM_from_str "1RB0LF_1LC0RF_1LG1LD_1LE0RD_1LA0LB_1LA1RD_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LF_1RG1RD_1RE0LD_1RA0RB_1RA1LD_1RD---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4732_18 : ~halts (TM_from_str "1RB0LF_1RC0LF_1RD1RA_1LE1RG_1LA1LE_0RB1LF_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0RF_1LD1LA_1RE1LG_1RA1RE_0LB1RF_---0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4732_19 : ~halts (TM_from_str "1RB0LF_1RC0LG_1RD0RE_1LE1LD_0LA1LA_---1LE_0RC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0RG_1LD0LE_1RE1RD_0RA1RA_---1RE_0LC1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4732_20 : ~halts (TM_from_str "1RB0LF_1RC1LC_1LD1RA_1RA1LE_0LG0RB_0RA1LF_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1RC_1RD1LA_1LA1RE_0RG0LB_0LA1RF_1LF---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4732_21 : ~halts (TM_from_str "1RB0LF_1RC1RF_1LD0RB_0LG1LE_1LB0LA_1LE0LD_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LF_1RD0LB_0RG1RE_1RB0RA_1RE0RD_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4732_22 : ~halts (TM_from_str "1RB0LG_0LB0RC_1RD0LF_0RE1RC_1LE0LA_0LC1LF_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RB0LC_1LD0RF_0LE1LC_1RE0RA_0RC1RF_---0LD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4732_23 : ~halts (TM_from_str "1RB0LG_1LC1LD_---1LD_1LA0RE_1RD1RF_1RE0LD_1LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1RD_---1RD_1RA0LE_1LD1LF_1LE0RD_1RA0RB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4732_24 : ~halts (TM_from_str "1RB0LG_1LC1RF_---1LD_0LE0RA_1LA0LB_0LD1RG_0RD1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LF_---1RD_0RE0LA_1RA0RB_0RD1LG_0LD1LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
