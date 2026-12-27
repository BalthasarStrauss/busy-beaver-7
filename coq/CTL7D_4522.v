(* CTL7D_4522.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4522) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4522_00 : ~halts (TM_from_str "1RB0LA_1LC0LG_1RF1LD_0RE---_1LG0LC_0RF1RE_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RG_1LF1RD_0LE---_1RG0RC_0LF1LE_---1RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4522_01 : ~halts (TM_from_str "1RB0LA_1LC1LE_0RE0RD_1LA0LD_1LD0LF_0RF1RG_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1RE_0LE0LD_1RA0RD_1RD0RF_0LF1LG_1LC---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4522_02 : ~halts (TM_from_str "1RB0LA_1RC0RD_1LD0RF_0LD0LE_1LA1LE_0LG---_0RG1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LD_1RD0LF_0RD0RE_1RA1RE_0RG---_0LG1LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4522_03 : ~halts (TM_from_str "1RB0LA_1RC0RD_1LD0RG_0LD0LE_1LA1LF_1LA---_0RG1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LD_1RD0LG_0RD0RE_1RA1RF_1RA---_0LG1LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4522_04 : ~halts (TM_from_str "1RB0LB_0RC0RB_0LD0RF_1LE---_0LA1LD_1LA0LG_1LG0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC0LB_0RD0LF_1RE---_0RA1RD_1RA0RG_1RG0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4522_05 : ~halts (TM_from_str "1RB0LB_1LA0RC_0RC0RD_1LE0LG_0LE1LF_1LG0LF_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RA0LC_0LC0LD_1RE0RG_0RE1RF_1RG0RF_1RA---") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4522_06 : ~halts (TM_from_str "1RB0LC_1LA0LF_1RD---_0RD1RE_1LF0LA_---1LG_1RB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0RF_1LD---_0LD1LE_1RF0RA_---1RG_1LB0RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4522_07 : ~halts (TM_from_str "1RB0LC_1RC0RD_1LD1LG_1RE1LD_0RB1RF_---1RA_0RF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LD_1RD1RG_1LE1RD_0LB1LF_---1LA_0LF1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4522_08 : ~halts (TM_from_str "1RB0LD_1LB0RC_0RE1LD_1RE0RD_1RA0LF_---1LG_0LC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RB0LC_0LE1RD_1LE0LD_1LA0RF_---1RG_0RC1RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4522_09 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA0LE_0LD1LE_0LC1RF_0RF1RG_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LB_1RA0RE_0RD1RE_0RC1LF_0LF1LG_0RB---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4522_10 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LA0LE_0LD1LE_0LC1RG_0LD---_0RG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LF_1RA0RE_0RD1RE_0RC1LG_0RD---_0LG0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4522_11 : ~halts (TM_from_str "1RB0LE_0LC1RD_0RG0RD_1LA0RG_0LE1LF_0LA0LF_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC1LD_0LG0LD_1RA0LG_0RE1RF_0RA0RF_0LB---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4522_12 : ~halts (TM_from_str "1RB0LE_0LC1RD_1LA1LC_1LG1RE_1LA1RF_0RD1RB_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC1LD_1RA1RC_1RG1LE_1RA1LF_0LD1LB_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4522_13 : ~halts (TM_from_str "1RB0LE_0RC1LF_1RD---_1RE0RD_0LB0LA_0LC1LG_1RB1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1RF_1LD---_1LE0LD_0RB0RA_0RC1RG_1LB1RE") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4522_14 : ~halts (TM_from_str "1RB0LE_1RC---_0RD0RE_1LE0LG_1LF0LE_0LG0LA_0RG1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC---_0LD0LE_1RE0RG_1RF0RE_0RG0RA_0LG1LB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4522_15 : ~halts (TM_from_str "1RB0LE_1RC0RA_1RD1RD_1RE0RB_0LF0LA_0RG1LF_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LA_1LD1LD_1LE0LB_0RF0RA_0LG1RF_---1RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4522_16 : ~halts (TM_from_str "1RB0LE_1RC0RA_1RD1RD_1RE0RB_0LF0LA_1RG1LF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LA_1LD1LD_1LE0LB_0RF0RA_1LG1RF_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4522_17 : ~halts (TM_from_str "1RB0LF_0RC1RE_1LD0LG_0LD1LA_0RE0RB_1LG0LA_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LE_1RD0RG_0RD1RA_0LE0LB_1RG0RA_1RA---") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4522_18 : ~halts (TM_from_str "1RB0LF_1LC0RG_1LA0RD_1RE1LD_---1RC_0LG1LF_1RB1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LG_1RA0LD_1LE1RD_---1LC_0RG1RF_1LB1RB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4522_19 : ~halts (TM_from_str "1RB0LF_1LC1RC_1LA0RD_1RG1LE_1RB1LG_0LE1LF_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LC_1RA0LD_1LG1RE_1LB1RG_0RE1RF_---1RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4522_20 : ~halts (TM_from_str "1RB0LF_1LC1RE_0RE1LD_0LC---_1LA0RB_0LF1LG_0LC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LE_0LE1RD_0RC---_1RA0LB_0RF1RG_0RC0RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4522_21 : ~halts (TM_from_str "1RB0LF_1RC0RA_1LD0RC_1LE1RC_1LF0LF_1LA1LG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_1RD0LC_1RE1LC_1RF0RF_1RA1RG_0RC---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4522_22 : ~halts (TM_from_str "1RB0LG_0RC1RF_1LD0LE_1RE1LA_0RF1LC_1LE1RB_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LF_1RD0RE_1LE1RA_0LF1RC_1RE1LB_---0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4522_23 : ~halts (TM_from_str "1RB0LG_1LC1LD_1RC1LB_1LA0RE_1RF1LE_---1RD_0LC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1RD_1LC1RB_1RA0LE_1LF1RE_---1LD_0RC1RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4522_24 : ~halts (TM_from_str "1RB0LG_1RC1LE_1LD0RF_0RA0LB_0LA1RD_1RF1RA_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1RE_1RD0LF_0LA0RB_0RA1LD_1LF1LA_---0RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
