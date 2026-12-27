(* CTL7D_4681.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4681) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4681_00 : ~halts (TM_from_str "1RB1LD_1LC0RD_---1RD_1RF0LE_1LA1LE_1RG1LF_0LD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LD_---1LD_1LF0RE_1RA1RE_1LG1RF_0RD0LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4681_01 : ~halts (TM_from_str "1RB1LD_1LC0RE_---0LD_1RE0LG_0LF0RD_1RD1LA_1LD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LE_---0RD_1LE0RG_0RF0LD_1LD1RA_1RD0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4681_02 : ~halts (TM_from_str "1RB1LD_1LC1RF_---0LD_1RE0LG_0LF0RD_1RE1LA_1LD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LF_---0RD_1LE0RG_0RF0LD_1LE1RA_1RD0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4681_03 : ~halts (TM_from_str "1RB1LD_1LC1RF_0LG0LD_1RE0LC_1RB---_0RB1RE_0RF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LF_0RG0RD_1LE0RC_1LB---_0LB1LE_0LF0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4681_04 : ~halts (TM_from_str "1RB1LD_1RC1RD_1RD---_1RE0RG_1LF0RA_1LG0LG_1RD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LD_1LD---_1LE0LG_1RF0LA_1RG0RG_1LD0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4681_05 : ~halts (TM_from_str "1RB1LE_0LC0RE_---0LD_0LE0RB_1RF0LG_1RD1LF_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC0LE_---0RD_0RE0LB_1LF0RG_1LD1RF_1RA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4681_06 : ~halts (TM_from_str "1RB1LE_0RC0LG_1RD1RA_0RE---_1RF0LA_1LB1LG_1LA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0RG_1LD1LA_0LE---_1LF0RA_1RB1RG_1RA1RF") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4681_07 : ~halts (TM_from_str "1RB1LE_0RC1LA_1RD1RF_1LB1RD_0LA0LB_0RG1RC_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1RA_1LD1LF_1RB1LD_0RA0RB_0LG1LC_---0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4681_08 : ~halts (TM_from_str "1RB1LE_0RC1RB_1LD0RB_1LA0LC_0LC0LF_1LG0LA_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LB_1RD0LB_1RA0RC_0RC0RF_1RG0RA_0LD---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4681_09 : ~halts (TM_from_str "1RB1LE_1LC0RE_---0LD_1LA1LD_1RF0LD_1RG1LF_0LE0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LE_---0RD_1RA1RD_1LF0RD_1LG1RF_0RE0LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4681_10 : ~halts (TM_from_str "1RB1LE_1LC1RG_1RF0RD_1LA1RD_1LC0LA_---1RB_1RC0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LG_1LF0LD_1RA1LD_1RC0RA_---1LB_1LC0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4681_11 : ~halts (TM_from_str "1RB1LF_0LC1LB_0RD1LC_0LF1RE_1RD0RB_1LE1LG_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC1RB_0LD1RC_0RF1LE_1LD0LB_1RE1RG_---1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4681_12 : ~halts (TM_from_str "1RB1LF_0RC0RE_0RD---_1RE1RB_1LA1RD_1LG1LF_0RD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0LE_0LD---_1LE1LB_1RA1LD_1RG1RF_0LD0RG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4681_13 : ~halts (TM_from_str "1RB1LF_1LC0LB_1LE1LD_0LB1LC_1RA1RF_1RG0RE_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0RB_1RE1RD_0RB1RC_1LA1LF_1LG0LE_1RD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4681_14 : ~halts (TM_from_str "1RB1LF_1LC0LC_0RE1LD_1RE0LB_1LF0RC_0LA1LG_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0RC_0LE1RD_1LE0RB_1RF0LC_0RA1RG_---0LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4681_15 : ~halts (TM_from_str "1RB1LF_1LC1RD_---0LD_1RE1LA_0LD0RF_1RE0LG_1LF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LD_---0RD_1LE1RA_0RD0LF_1LE0RG_1RF0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4681_16 : ~halts (TM_from_str "1RB1LF_1LC1RG_1LD0RD_1LA1RE_1RC1RD_1LC0LA_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LG_1RD0LD_1RA1LE_1LC1LD_1RC0RA_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4681_17 : ~halts (TM_from_str "1RB1LF_1RC0RA_0LD0RG_1LE1LD_1LF0LE_1RB0LD_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LA_0RD0LG_1RE1RD_1RF0RE_1LB0RD_---0LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4681_18 : ~halts (TM_from_str "1RB1LF_1RC1LA_1LD1RG_1RF0LE_0LE1RD_0RB0RF_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1RA_1RD1LG_1LF0RE_0RE1LD_0LB0LF_0LB---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4681_19 : ~halts (TM_from_str "1RB1LG_0RC1LC_1LD1RC_1LE0RF_1LA0LD_0RB1RD_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1RC_1RD1LC_1RE0LF_1RA0RD_0LB1LD_0RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4681_20 : ~halts (TM_from_str "1RB1LG_1LC---_1RE1LD_1LE1LD_1RF0LC_0LA0RE_0LD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC---_1LE1RD_1RE1RD_1LF0RC_0RA0LE_0RD1RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4681_21 : ~halts (TM_from_str "1RB1LG_1LC1LD_0LB1LA_0LE0LD_1RE1RF_1LB0RF_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1RD_0RB1RA_0RE0RD_1LE1LF_1RB0LF_---1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4681_22 : ~halts (TM_from_str "1RB1LG_1LC1RE_1LD0LC_1LA1LD_1RA0RF_1RE1LA_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LE_1RD0RC_1RA1RD_1LA0LF_1LE1RA_---1LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4681_23 : ~halts (TM_from_str "1RB1LG_1LC1RE_1RE1LD_0LC0LF_1RB0RC_0LA0LB_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LE_1LE1RD_0RC0RF_1LB0LC_0RA0RB_---0LC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4681_24 : ~halts (TM_from_str "1RB1LG_1RC1LA_1LD0RF_0RF1LE_---1LB_1LA1RF_1LD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1RA_1RD0LF_0LF1RE_---1RB_1RA1LF_1RD0RA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
