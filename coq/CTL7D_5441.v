(* CTL7D_5441.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5441) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5441_00 : ~halts (TM_from_str "1RB1LE_1RC0LE_1RD0LG_1LB0RF_1LB0RC_1LA1RC_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0RE_1LD0RG_1RB0LF_1RB0LC_1RA1LC_---0RA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5441_01 : ~halts (TM_from_str "1RB1LE_1RC0RC_1LD0LF_---1LA_1RF1LG_0RB1RA_0RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LC_1RD0RF_---1RA_1LF1RG_0LB1LA_0LA0RG") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5441_02 : ~halts (TM_from_str "1RB1LE_1RC0RG_1LD0LE_1RB1LA_0LF1RD_0RD0LF_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LG_1RD0RE_1LB1RA_0RF1LD_0LD0RF_---1LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5441_03 : ~halts (TM_from_str "1RB1LF_0RC---_1RD1LG_1RE0RG_0LA0LC_0RE0LE_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC---_1LD1RG_1LE0LG_0RA0RC_0LE0RE_0LF---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5441_04 : ~halts (TM_from_str "1RB1LF_0RC0RE_0LD---_1RE1RB_1LA1RD_1LG1RG_0RD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0LE_0RD---_1LE1LB_1RA1LD_1RG1LG_0LD0RG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5441_05 : ~halts (TM_from_str "1RB1LF_1LC0LC_---1RD_1RB0RE_0RF1RC_1LG1LF_0RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0RC_---1LD_1LB0LE_0LF1LC_1RG1RF_0LA0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5441_06 : ~halts (TM_from_str "1RB1LF_1LC0RA_---1LD_0LE1LD_1LA0LF_0RG1LB_1RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LA_---1RD_0RE1RD_1RA0RF_0LG1RB_1LA1LB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5441_07 : ~halts (TM_from_str "1RB1LF_1LC0RE_1LD0LD_0RB1LF_0RF1RC_1RG1LC_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LE_1RD0RD_0LB1RF_0LF1LC_1LG1RC_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5441_08 : ~halts (TM_from_str "1RB1LF_1RC0RE_1RD1RG_0LE0RG_1LF0LA_1LC1LE_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LE_1LD1LG_0RE0LG_1RF0RA_1RC1RE_---1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5441_09 : ~halts (TM_from_str "1RB1LG_0LC0RC_1LD1RC_0RB0LE_1LF1LB_1LA0RF_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC0LC_1RD1LC_0LB0RE_1RF1RB_1RA0LF_0LB---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5441_10 : ~halts (TM_from_str "1RB1LG_0LC1RD_1RB1LA_0LE1RE_---1RF_1LG0RA_0LC1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC1LD_1LB1RA_0RE1LE_---1LF_1RG0LA_0RC1RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5441_11 : ~halts (TM_from_str "1RB1LG_1LC0LF_---0RD_1LA1RE_1RF1RC_1LG1RA_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0RF_---0LD_1RA1LE_1LF1LC_1RG1LA_0RA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5441_12 : ~halts (TM_from_str "1RB1LG_1RC---_1LD1RA_0LE0LD_1LF0RA_1RG0RD_1RE0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC---_1RD1LA_0RE0RD_1RF0LA_1LG0LD_1LE0LE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5441_13 : ~halts (TM_from_str "1RB1LG_1RC1LE_1RD1LF_0LB0RF_---1LC_0RA0LA_0RF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1RE_1LD1RF_0RB0LF_---1RC_0LA0RA_0LF0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5441_14 : ~halts (TM_from_str "1RB1RA_0LB1LC_0LD0RG_1LE1LC_1LF0LE_0RA0LC_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RB1RC_0RD0LG_1RE1RC_1RF0RE_0LA0RC_---1LF") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5441_15 : ~halts (TM_from_str "1RB1RA_0RC0RG_1LD0LB_1LE1LD_0RA1LF_1LB0LD_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0LG_1RD0RB_1RE1RD_0LA1RF_1RB0RD_---0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5441_16 : ~halts (TM_from_str "1RB1RA_0RC0RG_1LD1LD_1LE1LD_0RA1LF_1LB0LD_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0LG_1RD1RD_1RE1RD_0LA1RF_1RB0RD_---0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5441_17 : ~halts (TM_from_str "1RB1RA_0RC1RF_1LD1RE_0LD0LE_1LA0LA_1RE1RG_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC1LF_1RD1LE_0RD0RE_1RA0RA_1LE1LG_---0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5441_18 : ~halts (TM_from_str "1RB1RA_1LC---_1LD0LD_1RE0LA_0RC1RF_0RG0RE_1RC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC---_1RD0RD_1LE0RA_0LC1LF_0LG0LE_1LC1LB") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5441_19 : ~halts (TM_from_str "1RB1RA_1LC0RE_1LF0LD_1RA0LB_1RA1RD_1LG1LC_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LE_1RF0RD_1LA0RB_1LA1LD_1RG1RC_1LD---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5441_20 : ~halts (TM_from_str "1RB1RA_1RC0RG_0LD0RE_0LF0LE_1RA0LF_1LB1LD_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LG_0RD0LE_0RF0RE_1LA0RF_1RB1RD_1RE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5441_21 : ~halts (TM_from_str "1RB1RA_1RC1RG_0LC0RD_1RE---_0LF1LE_1RA1LE_0RA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC1LG_0RC0LD_1LE---_0RF1RE_1LA1RE_0LA0LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5441_22 : ~halts (TM_from_str "1RB1RA_1RC1RG_1RD1RF_1LE1RD_1LB0LD_---0LB_0RA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC1LG_1LD1LF_1RE1LD_1RB0RD_---0RB_0LA0LB") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5441_23 : ~halts (TM_from_str "1RB1RB_0RC1RC_1RD1RA_1RE0RG_1LF1LE_1RA0LE_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_0LC1LC_1LD1LA_1LE0LG_1RF1RE_1LA0RE_---1LF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5441_24 : ~halts (TM_from_str "1RB1RB_1LC0RA_---1LD_0LE1LD_1LA0LF_0RG1LB_1LF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC0LA_---1RD_0RE1RD_1RA0RF_0LG1RB_1RF1LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
