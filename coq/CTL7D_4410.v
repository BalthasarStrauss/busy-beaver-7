(* CTL7D_4410.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4410) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4410_00 : ~halts (TM_from_str "1RB---_0LC0RE_1LA0RD_1LB0LD_0RE0RF_1LG0LB_0LG1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LE_1RA0LD_1RB0RD_0LE0LF_1RG0RB_0RG1RD") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4410_01 : ~halts (TM_from_str "1RB---_0RC0LG_0RD0RF_1LE1LG_0LE1RF_1LB0RD_0LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RG_0LD0LF_1RE1RG_0RE1LF_1RB0LD_0RA0RG") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4410_02 : ~halts (TM_from_str "1RB---_0RC0RB_0RD0RG_1LD1RE_0LA1LF_1LE0LF_1LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LB_0LD0LG_1RD1LE_0RA1RF_1RE0RF_1RA0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4410_03 : ~halts (TM_from_str "1RB---_0RC0RB_1LD0RF_0LD1LE_0LA0LE_1RF0LG_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LB_1RD0LF_0RD1RE_0RA0RE_1LF0RG_1RA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4410_04 : ~halts (TM_from_str "1RB---_0RC1RE_1LD1RG_0LD1LA_0LF1LF_0LA0LE_0RG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LE_1RD1LG_0RD1RA_0RF1RF_0RA0RE_0LG0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4410_05 : ~halts (TM_from_str "1RB---_1LC0LF_1LD1RD_0RE0LD_1LF0LC_1LA1RG_0RG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RF_1RD1LD_0LE0RD_1RF0RC_1RA1LG_0LG0LB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4410_06 : ~halts (TM_from_str "1RB---_1LC0LG_1LA1LD_1LE1RF_0RD1LC_0RB0RF_1LG1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RG_1RA1RD_1RE1LF_0LD1RC_0LB0LF_1RG1RD") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4410_07 : ~halts (TM_from_str "1RB---_1LC0RC_1RE0LD_1RA1LF_1LD1LB_0LG0RG_1RA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LC_1LE0RD_1LA1RF_1RD1RB_0RG0LG_1LA1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4410_08 : ~halts (TM_from_str "1RB---_1RC0RC_0RD1RG_1LE1LF_0LE1RD_1LA0LF_1LB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LC_0LD1LG_1RE1RF_0RE1LD_1RA0RF_1RB0RB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4410_09 : ~halts (TM_from_str "1RB---_1RC1RB_1LD0LE_0LF0LC_1LD0RA_1LG0RA_0RE1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LB_1RD0RE_0RF0RC_1RD0LA_1RG0LA_0LE1RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4410_10 : ~halts (TM_from_str "1RB0LA_1LC0LC_1RE0LD_0LC---_0RE0RF_1LG1LA_0LG1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RC_1LE0RD_0RC---_0LE0LF_1RG1RA_0RG1LF") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4410_11 : ~halts (TM_from_str "1RB0LA_1LC0LE_1LA1LD_0RB---_1RF1LA_0RF1RG_1LG0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RE_1RA1RD_0LB---_1LF1RA_0LF1LG_1RG0RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4410_12 : ~halts (TM_from_str "1RB0LA_1LC0LE_1RF0LD_0RE---_0LC1LA_0RF1RG_1LE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RE_1LF0RD_0LE---_0RC1RA_0LF1LG_1RE0RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4410_13 : ~halts (TM_from_str "1RB0LA_1LC0LG_0LC0LD_1RE---_0RE1RF_1LG0RG_0LC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RG_0RC0RD_1LE---_0LE1LF_1RG0LG_0RC1RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4410_14 : ~halts (TM_from_str "1RB0LA_1LC0LG_0LG0LD_1RE1RF_0RE1LD_---0RB_0RE1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RG_0RG0RD_1LE1LF_0LE1RD_---0LB_0LE1RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4410_15 : ~halts (TM_from_str "1RB0LA_1LC0LG_1LE0LD_1RE---_0RE1RF_1LG0RB_0LC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RG_1RE0RD_1LE---_0LE1LF_1RG0LB_0RC1RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4410_16 : ~halts (TM_from_str "1RB0LA_1RC---_1LD0LF_0RG0LE_1LF0LE_1RG1LA_1RE0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC---_1RD0RF_0LG0RE_1RF0RE_1LG1RA_1LE0LC") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4410_17 : ~halts (TM_from_str "1RB0LC_0RC1RE_1LD0LG_0LE---_0RA0LF_1LG0LC_1RA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1LE_1RD0RG_0RE---_0LA0RF_1RG0RC_1LA0LC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4410_18 : ~halts (TM_from_str "1RB0LC_1LA0LF_1RD---_0RD1RE_1LB0LA_0RB1LG_1RB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0RF_1LD---_0LD1LE_1RB0RA_0LB1RG_1LB0RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4410_19 : ~halts (TM_from_str "1RB0LC_1RC0LE_1LD0RB_---1LC_1RA1LF_0RC1LG_1LA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0RE_1RD0LB_---1RC_1LA1RF_0LC1RG_1RA1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4410_20 : ~halts (TM_from_str "1RB0LD_1RC1LC_1LA0RF_0LE1LD_1RE1LB_0RG0LA_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1RC_1RA0LF_0RE1RD_1LE1RB_0LG0RA_---1RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4410_21 : ~halts (TM_from_str "1RB0LE_1LC1LD_1RC1LB_1LA0RA_1RF1LG_1RD---_0LC1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1RD_1LC1RB_1RA0LA_1LF1RG_1LD---_0RC1RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4410_22 : ~halts (TM_from_str "1RB0LE_1RC---_0RD0RE_1LE0RG_1LF0LE_0LG0LA_0RG1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC---_0LD0LE_1RE0LG_1RF0RE_0RG0RA_0LG1LB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4410_23 : ~halts (TM_from_str "1RB0LE_1RC0RF_1RD0RE_1LA0RC_0LD0LF_0RC0LG_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LF_1LD0LE_1RA0LC_0RD0RF_0LC0RG_1RE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4410_24 : ~halts (TM_from_str "1RB0LF_0LC0RD_1LA0LB_1RE---_0RB0RG_0LF1LB_0RG0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0LD_1RA0RB_1LE---_0LB0LG_0RF1RB_0LG0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
