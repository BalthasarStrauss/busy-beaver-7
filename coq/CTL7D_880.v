(* CTL7D_880.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 880) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_880_00 : ~halts (TM_from_str "1RB1LA_1RC1LF_1RD0LB_1RE1RB_1RF0RD_1LG0LC_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1RF_1LD0RB_1LE1LB_1LF0LD_1RG0RC_---1LA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_880_01 : ~halts (TM_from_str "1RB1LA_1RC1LF_1RD0LE_1RE0RG_1LB0LA_---0LB_1LB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1RF_1LD0RE_1LE0LG_1RB0RA_---0RB_1RB0LA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_880_02 : ~halts (TM_from_str "1RB1LA_1RC1LF_1RD0LG_1RE1RB_1RF0RD_1LA0LC_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1RF_1LD0RG_1LE1LB_1LF0LD_1RA0RC_---1RF") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_880_03 : ~halts (TM_from_str "1RB1LA_1RC1LF_1RD0RD_1LE0LB_1RG0RB_0LA1LD_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1RF_1LD0LD_1RE0RB_1LG0LB_0RA1RD_---0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_880_04 : ~halts (TM_from_str "1RB1LA_1RC1LF_1RD0RD_1RE1RB_1RF---_1LA0LG_1RB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1RF_1LD0LD_1LE1LB_1LF---_1RA0RG_1LB0RB") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_880_05 : ~halts (TM_from_str "1RB1LA_1RC1LF_1RD0RE_1LE0RB_1RG0LA_0LB1LE_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1RF_1LD0LE_1RE0LB_1LG0RA_0RB1RE_---0LB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_880_06 : ~halts (TM_from_str "1RB1LA_1RC1LG_0RD1RE_1LE0RC_1LF0RG_---0LB_1RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1RG_0LD1LE_1RE0LC_1RF0LG_---0RB_1LA0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_880_07 : ~halts (TM_from_str "1RB1LA_1RC1LG_1LD---_1RE0LE_0LA1RF_0RG0RB_1RD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1RG_1RD---_1LE0RE_0RA1LF_0LG0LB_1LD0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_880_08 : ~halts (TM_from_str "1RB1LA_1RC1LG_1LD0RB_1RE1LD_---1RF_1LG0RD_0RF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1RG_1RD0LB_1LE1RD_---1LF_1RG0LD_0LF0RA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_880_09 : ~halts (TM_from_str "1RB1LA_1RC1LG_1LD0RD_1LG0RE_1RF1LE_---1RD_1LE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1RG_1RD0LD_1RG0LE_1LF1RE_---1LD_1RE0RA") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_880_10 : ~halts (TM_from_str "1RB1LA_1RC1LG_1LD0RD_1LG0RE_1RF1LE_---1RD_1RE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1RG_1RD0LD_1RG0LE_1LF1RE_---1LD_1LE0RA") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_880_11 : ~halts (TM_from_str "1RB1LA_1RC1LG_1RD0LB_0RE1RG_1LF0LA_0LE---_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1RG_1LD0RB_0LE1LG_1RF0RA_0RE---_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_880_12 : ~halts (TM_from_str "1RB1LA_1RC1LG_1RD0LB_0RE1RG_1LF0LA_0LF0LA_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1RG_1LD0RB_0LE1LG_1RF0RA_0RF0RA_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_880_13 : ~halts (TM_from_str "1RB1LA_1RC1LG_1RD0LG_0RE---_1RF0LC_1LA0RA_0LD1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1RG_1LD0RG_0LE---_1LF0RC_1RA0LA_0RD1RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_880_14 : ~halts (TM_from_str "1RB1LA_1RC1RB_0RD1RD_1RE0RF_1LF0LC_1RG0LE_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1LB_0LD1LD_1LE0LF_1RF0RC_1LG0RE_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_880_15 : ~halts (TM_from_str "1RB1LA_1RC1RB_0RD1RD_1RE0RF_1LF1RE_1RG0LE_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1LB_0LD1LD_1LE0LF_1RF1LE_1LG0RE_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_880_16 : ~halts (TM_from_str "1RB1LA_1RC1RB_1LD0RA_1LG0LE_---1LF_1RG0LD_1RC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1LB_1RD0LA_1RG0RE_---1RF_1LG0RD_1LC0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_880_17 : ~halts (TM_from_str "1RB1LA_1RC1RB_1LD1RD_1LE0RD_0LA0LF_0LB1LG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1LB_1RD1LD_1RE0LD_0RA0RF_0RB1RG_---0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_880_18 : ~halts (TM_from_str "1RB1LA_1RC1RB_1RD0LA_1LE1LA_0RF0LE_0LD1RG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1LB_1LD0RA_1RE1RA_0LF0RE_0RD1LG_0LD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_880_19 : ~halts (TM_from_str "1RB1LA_1RC1RB_1RD0LD_1LE1LA_0RF0LE_0LD1RG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1LB_1LD0RD_1RE1RA_0LF0RE_0RD1LG_0LD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_880_20 : ~halts (TM_from_str "1RB1LA_1RC1RB_1RD0RC_1LE0RF_1LF0LE_0LA0RG_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1LB_1LD0LC_1RE0LF_1RF0RE_0RA0LG_---1LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_880_21 : ~halts (TM_from_str "1RB1LA_1RC1RB_1RD0RE_0LE0LA_1LD0LF_0LA1LG_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1LB_1LD0LE_0RE0RA_1RD0RF_0RA1RG_---1RF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_880_22 : ~halts (TM_from_str "1RB1LA_1RC1RC_1LD1RF_1RF1LE_1LB0LD_0RG0RA_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1LC_1RD1LF_1LF1RE_1RB0RD_0LG0LA_---1RC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_880_23 : ~halts (TM_from_str "1RB1LA_1RC1RD_0LA0LE_1RG1LC_---1LF_0LB0LC_1RB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1LD_0RA0RE_1LG1RC_---1RF_0RB0RC_1LB0LA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_880_24 : ~halts (TM_from_str "1RB1LA_1RC1RD_0LA0RG_1RC0LE_---1LF_1RA0LD_1RC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1LD_0RA0LG_1LC0RE_---1RF_1LA0RD_1LC0LF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
