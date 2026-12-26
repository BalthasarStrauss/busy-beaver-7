(* CTL7D_2248.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2248) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2248_00 : ~halts (TM_from_str "1RB1LA_1RC0LE_0RD0LC_1LA1RF_---0LF_0RB1LG_1RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0RE_0LD0RC_1RA1LF_---0RF_0LB1RG_1LA0RB") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2248_01 : ~halts (TM_from_str "1RB1LA_1RC0LG_1RD0LB_0RE1RF_1LF0LA_0LE0LC_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0RG_1LD0RB_0LE1LF_1RF0RA_0RE0RC_---1LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2248_02 : ~halts (TM_from_str "1RB1LA_1RC0RA_1LD1LC_0RA0LE_1LC0LF_1LA0LG_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LA_1RD1RC_0LA0RE_1RC0RF_1RA0RG_---1LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_2248_03 : ~halts (TM_from_str "1RB1LA_1RC0RF_1RD0RB_1RE0LG_0LA---_1RB1LG_0LF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LF_1LD0LB_1LE0RG_0RA---_1LB1RG_0RF0RD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2248_04 : ~halts (TM_from_str "1RB1LA_1RC1LC_1RD0LC_0LB0RE_1RF---_1RG0RC_1RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1RC_1LD0RC_0RB0LE_1LF---_1LG0LC_1LA1LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2248_05 : ~halts (TM_from_str "1RB1LA_1RC1LD_1LA1RE_1RA0LD_---0LF_1RG1RF_0RD0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1RD_1RA1LE_1LA0RD_---0RF_1LG1LF_0LD0LF") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2248_06 : ~halts (TM_from_str "1RB1LA_1RC1LE_0RD1RF_1LA0LF_1RG0LA_0LG0RE_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1RE_0LD1LF_1RA0RF_1LG0RA_0RG0LE_---0LB") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_2248_07 : ~halts (TM_from_str "1RB1LA_1RC1LE_1LD1RF_0LA0RE_0RG1LD_1LE0RB_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1RE_1RD1LF_0RA0LE_0LG1RD_1RE0LB_---0LE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2248_08 : ~halts (TM_from_str "1RB1LA_1RC1LE_1LD1RF_1RB1RB_1RG0LA_0LF0RE_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1RE_1RD1LF_1LB1LB_1LG0RA_0RF0LE_---0LD") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2248_09 : ~halts (TM_from_str "1RB1LA_1RC1LG_1LD1RF_1LA1RE_1RF0LF_0RC1LG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1RG_1RD1LF_1RA1LE_1LF0RF_0LC1RG_---0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2248_10 : ~halts (TM_from_str "1RB1LA_1RC1RD_0RD0LG_1LE0RA_1LF0LF_1LC0LB_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1LD_0LD0RG_1RE0LA_1RF0RF_1RC0RB_---1RC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2248_11 : ~halts (TM_from_str "1RB1LA_1RC1RF_1RD1LG_0RE---_1LA0LE_1RG0RA_1LC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1LF_1LD1RG_0LE---_1RA0RE_1LG0LA_1RC0RC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2248_12 : ~halts (TM_from_str "1RB1LA_1RC1RG_1LD---_1LE0LE_0RF1LF_1RA0LD_1RE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1LG_1RD---_1RE0RE_0LF1RF_1LA0RD_1LE0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2248_13 : ~halts (TM_from_str "1RB1LB_0LC0LB_1RF1RD_1RE1RG_1LA0RA_1RC0RC_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RC0RB_1LF1LD_1LE1LG_1RA0LA_1LC0LC_---0LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2248_14 : ~halts (TM_from_str "1RB1LB_0LC0RD_0RE1LD_1LC0LA_1LF1RE_---0LG_1RD1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RC0LD_0LE1RD_1RC0RA_1RF1LE_---0RG_1LD1LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2248_15 : ~halts (TM_from_str "1RB1LB_0LC0RE_0LD1LC_1RA0LD_0LE1RF_1RG1LD_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RC0LE_0RD1RC_1LA0RD_0RE1LF_1LG1RD_0LD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2248_16 : ~halts (TM_from_str "1RB1LB_0LC0RF_0RA1LD_1LE0LA_1LC0RB_1RG1LF_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RC0LF_0LA1RD_1RE0RA_1RC0LB_1LG1RF_---1LE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2248_17 : ~halts (TM_from_str "1RB1LB_0LC1LE_---0RD_1LA0RG_1RG0LF_1LG0LB_1RD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RC1RE_---0LD_1RA0LG_1LG0RF_1RG0RB_1LD1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2248_18 : ~halts (TM_from_str "1RB1LB_0LC1LG_1RD1LC_---0RE_1RF1LC_1LA1RF_1RB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RC1RG_1LD1RC_---0LE_1LF1RC_1RA1LF_1LB0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2248_19 : ~halts (TM_from_str "1RB1LB_0RC0LD_0RD1LC_1LE0LA_1LF0RG_1LB1LG_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0RD_0LD1RC_1RE0RA_1RF0LG_1RB1RG_---0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2248_20 : ~halts (TM_from_str "1RB1LB_0RC0LE_0RD1LC_1LE0LA_1LF0LA_1LB1LG_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0RE_0LD1RC_1RE0RA_1RF0RA_1RB1RG_---1RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2248_21 : ~halts (TM_from_str "1RB1LB_0RC0LF_1LD1RE_0LA0RD_1RD---_0LG0LB_1RB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0RF_1RD1LE_0RA0LD_1LD---_0RG0RB_1LB0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2248_22 : ~halts (TM_from_str "1RB1LB_0RC1RC_1RD0LA_1LE0RG_0LF0LD_1RB---_1LD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC1LC_1LD0RA_1RE0LG_0RF0RD_1LB---_1RD0LB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2248_23 : ~halts (TM_from_str "1RB1LB_0RC1RF_1LD---_1LE0LE_1RB0LD_1LA0RG_0LB1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC1LF_1RD---_1RE0RE_1LB0RD_1RA0LG_0RB1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2248_24 : ~halts (TM_from_str "1RB1LB_0RC1RF_1LD---_1LE0LE_1RB0LD_1LA0RG_1LD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC1LF_1RD---_1RE0RE_1LB0RD_1RA0LG_1RD1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
