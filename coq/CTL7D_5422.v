(* CTL7D_5422.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5422) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5422_00 : ~halts (TM_from_str "1RB0LC_1RC1RD_1LB0LE_0RA1LA_1LF0RG_0RD0RA_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LD_1RB0RE_0LA1RA_1RF0LG_0LD0LA_0LE---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5422_01 : ~halts (TM_from_str "1RB0LD_0LC1RC_1RF1LD_1LA1LE_1LC1RF_---1RG_0RB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC1LC_1LF1RD_1RA1RE_1RC1LF_---1LG_0LB0LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5422_02 : ~halts (TM_from_str "1RB0LD_0RC0LF_1LD0LA_0LE1RF_1RD1LE_1RG0RA_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0RF_1RD0RA_0RE1LF_1LD1RE_1LG0LA_---0LD") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5422_03 : ~halts (TM_from_str "1RB0LD_0RC0LG_1LD0LA_0LE1LC_1RF1LE_---1RG_1LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0RG_1RD0RA_0RE1RC_1LF1RE_---1LG_1RD0LA") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5422_04 : ~halts (TM_from_str "1RB0LD_0RC0RF_1LB1LD_1LE1LB_0RC1LA_---1RG_1RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LF_1RB1RD_1RE1RB_0LC1RA_---1LG_1LA1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5422_05 : ~halts (TM_from_str "1RB0LD_0RC0RF_1LD0LB_1LE1LB_0RC1LA_---1RG_1RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LF_1RD0RB_1RE1RB_0LC1RA_---1LG_1LA1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5422_06 : ~halts (TM_from_str "1RB0LD_0RC1RB_1RD0RF_1LE1LE_1LA1LE_---0RG_1LE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LB_1LD0LF_1RE1RE_1RA1RE_---0LG_1RE0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5422_07 : ~halts (TM_from_str "1RB0LD_1LC0RC_0RD1LA_1LE1RF_1LB0LA_1LC0RG_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LC_0LD1RA_1RE1LF_1RB0RA_1RC0LG_---1LC") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5422_08 : ~halts (TM_from_str "1RB0LD_1LC0RE_1RF0LD_1LA1LD_0RC1RG_0RA1RA_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LE_1LF0RD_1RA1RD_0LC1LG_0LA1LA_---0LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5422_09 : ~halts (TM_from_str "1RB0LD_1LC1LF_0RA1LB_1RD0RE_1RF1RC_0RG1RD_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1RF_0LA1RB_1LD0LE_1LF1LC_0LG1LD_---0RB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5422_10 : ~halts (TM_from_str "1RB0LD_1LC1RB_1RE0RD_1LA1RC_1LF0LD_1RD0LG_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1LB_1LE0LD_1RA1LC_1RF0RD_1LD0RG_---1RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5422_11 : ~halts (TM_from_str "1RB0LD_1RC0RA_1LA0RB_1LF1LE_1LA---_1LG0LC_1RC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LA_1RA0LB_1RF1RE_1RA---_1RG0RC_1LC0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5422_12 : ~halts (TM_from_str "1RB0LD_1RC0RC_1LA0RB_1LF0LE_0LC---_0LG0LB_0LC1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LC_1RA0LB_1RF0RE_0RC---_0RG0RB_0RC1RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5422_13 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LD0LB_1RE0LC_0RA0LF_---1LG_0LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LE_1RD0RB_1LE0RC_0LA0RF_---1RG_0RD1LG") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5422_14 : ~halts (TM_from_str "1RB0LD_1RC0RF_0LD0LG_1LA1LE_1LD1LD_0RA0RC_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LF_0RD0RG_1RA1RE_1RD1RD_0LA0LC_1LA---") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5422_15 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LA1LC_0LC1LE_1RF---_1LB0RG_1RG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LF_1RA1RC_0RC1RE_1LF---_1RB0LG_1LG0LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5422_16 : ~halts (TM_from_str "1RB0LD_1RC1LE_1LA1LG_1LA1LA_1RF0LE_1RB---_0RE0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1RE_1RA1RG_1RA1RA_1LF0RE_1LB---_0LE0LG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5422_17 : ~halts (TM_from_str "1RB0LE_0RC0LF_1RD1RF_1LD1LE_1LA1LE_---1RG_1RB0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0RF_1LD1LF_1RD1RE_1RA1RE_---1LG_1LB0LC") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5422_18 : ~halts (TM_from_str "1RB0LE_0RC0RE_1LD---_0LA0LB_1RF1LG_1RG1RB_0LD0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LE_1RD---_0RA0RB_1LF1RG_1LG1LB_0RD0LF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5422_19 : ~halts (TM_from_str "1RB0LE_0RC1RB_1RD1RF_1LD1RE_1LA1LE_---1RG_1LB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LB_1LD1LF_1RD1LE_1RA1RE_---1LG_1RB0RB") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5422_20 : ~halts (TM_from_str "1RB0LE_0RC1RB_1RD1RF_1LE0LG_1LA1LE_---1RG_1LB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LB_1LD1LF_1RE0RG_1RA1RE_---1LG_1RB0RB") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5422_21 : ~halts (TM_from_str "1RB0LE_1RC0LA_0RD0RC_1LA1RD_1RF1LE_0LG1RG_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0RA_0LD0LC_1RA1LD_1LF1RE_0RG1LG_---1LB") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5422_22 : ~halts (TM_from_str "1RB0LE_1RC1LA_1LD0RF_1RC0LB_1LD1LB_0LA0RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1RA_1RD0LF_1LC0RB_1RD1RB_0RA0LG_1LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5422_23 : ~halts (TM_from_str "1RB0LE_1RC1LD_1LD0RF_0LA0LA_1LD1LG_0RA1RB_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1RD_1RD0LF_0RA0RA_1RD1RG_0LA1LB_0RD---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5422_24 : ~halts (TM_from_str "1RB0LE_1RC1LG_1LD1RE_0LB0LA_1RC0RF_0RC1RF_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1RG_1RD1LE_0RB0RA_1LC0LF_0LC1LF_---1LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
