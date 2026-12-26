(* CTL7D_1371.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1371) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1371_00 : ~halts (TM_from_str "1RB1RA_1RC1LB_0RD1RG_1RE1RG_1LF1RA_1RA0LF_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC1RB_0LD1LG_1LE1LG_1RF1LA_1LA0RF_---1LF") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1371_01 : ~halts (TM_from_str "1RB1RA_1RC1LB_1LD1RF_1LE0LD_0LA0LE_0RG0RA_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC1RB_1RD1LF_1RE0RD_0RA0RE_0LG0LA_0LD---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1371_02 : ~halts (TM_from_str "1RB1RA_1RC1LB_1RD0LE_1LB0RC_0RB1LF_1LC0LG_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC1RB_1LD0RE_1RB0LC_0LB1RF_1RC0RG_1RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1371_03 : ~halts (TM_from_str "1RB1RA_1RC1LC_1LB1RD_0RG0LE_1LC1LF_0LA1LD_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC1RC_1RB1LD_0LG0RE_1RC1RF_0RA1RD_---0LF") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1371_04 : ~halts (TM_from_str "1RB1RA_1RC1LC_1RD0LC_1LE0RE_---1RF_1LB1RG_1RF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC1RC_1LD0RC_1RE0LE_---1LF_1RB1LG_1LF0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1371_05 : ~halts (TM_from_str "1RB1RA_1RC1LD_0LB0RE_0LG1LB_0LC1RF_1RA0LC_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC1RD_0RB0LE_0RG1RB_0RC1LF_1LA0RC_0LF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1371_06 : ~halts (TM_from_str "1RB1RA_1RC1LD_0LB0RE_0LG1LB_0LC1RF_1RA0LD_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC1RD_0RB0LE_0RG1RB_0RC1LF_1LA0RD_0LF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1371_07 : ~halts (TM_from_str "1RB1RA_1RC1LD_0LB0RE_0LG1LB_1LG1RF_1RA0LC_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC1RD_0RB0LE_0RG1RB_1RG1LF_1LA0RC_0LF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1371_08 : ~halts (TM_from_str "1RB1RA_1RC1LD_0RD---_1RE0RE_0LF0LE_1LG1LF_0RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC1RD_0LD---_1LE0LE_0RF0RE_1RG1RF_0LA0RE") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1371_09 : ~halts (TM_from_str "1RB1RA_1RC1LD_1LB0RE_0LA0LB_0LA1RF_0RG0LC_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC1RD_1RB0LE_0RA0RB_0RA1LF_0LG0RC_---0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1371_10 : ~halts (TM_from_str "1RB1RA_1RC1LD_1LB0RE_0LA0LB_0LA1RF_0RG1RC_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC1RD_1RB0LE_0RA0RB_0RA1LF_0LG1LC_---0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1371_11 : ~halts (TM_from_str "1RB1RA_1RC1LD_1LB0RE_0LA0LB_0LA1RF_1RG0LC_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC1RD_1RB0LE_0RA0RB_0RA1LF_1LG0RC_---1LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1371_12 : ~halts (TM_from_str "1RB1RA_1RC1LD_1LB0RE_0LA0LB_0LA1RF_1RG1RC_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC1RD_1RB0LE_0RA0RB_0RA1LF_1LG1LC_---0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1371_13 : ~halts (TM_from_str "1RB1RA_1RC1LD_1LB0RE_0LA0LB_0LD1RF_0RG1RC_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC1RD_1RB0LE_0RA0RB_0RD1LF_0LG1LC_---0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1371_14 : ~halts (TM_from_str "1RB1RA_1RC1LD_1LB0RE_0LA0LB_1LF1RF_0RG0LC_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC1RD_1RB0LE_0RA0RB_1RF1LF_0LG0RC_---0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1371_15 : ~halts (TM_from_str "1RB1RA_1RC1LD_1LB0RE_0LA0LB_1LF1RF_1RG1RC_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC1RD_1RB0LE_0RA0RB_1RF1LF_1LG1LC_---1LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1371_16 : ~halts (TM_from_str "1RB1RA_1RC1LD_1LD0RG_---0RE_1RA1LF_1LE0LF_0RB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC1RD_1RD0LG_---0LE_1LA1RF_1RE0RF_0LB0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1371_17 : ~halts (TM_from_str "1RB1RA_1RC1LD_1LD0RG_---1LE_1RA1LF_1LE0LF_0RB1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC1RD_1RD0LG_---1RE_1LA1RF_1RE0RF_0LB1LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1371_18 : ~halts (TM_from_str "1RB1RA_1RC1LD_1RD1LC_1RE0LD_0LB0RF_1RG---_1LA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC1RD_1LD1RC_1LE0RD_0RB0LF_1LG---_1RA0LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1371_19 : ~halts (TM_from_str "1RB1RA_1RC1LE_0RD0RE_1RE0RD_1RF0LB_0LF1LG_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC1RE_0LD0LE_1LE0LD_1LF0RB_0RF1RG_---1RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1371_20 : ~halts (TM_from_str "1RB1RA_1RC1LE_1RD---_1LB1LD_1LA0RF_1RE0LG_1LF1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC1RE_1LD---_1RB1RD_1RA0LF_1LE0RG_1RF1RD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1371_21 : ~halts (TM_from_str "1RB1RA_1RC1LF_0RD---_1RE0RE_0LF0LE_1LG1LF_0RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC1RF_0LD---_1LE0LE_0RF0RE_1RG1RF_0LA0RE") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1371_22 : ~halts (TM_from_str "1RB1RA_1RC1LF_0RD0LE_1RE1RA_0LB0LE_1LC1LG_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC1RF_0LD0RE_1LE1LA_0RB0RE_1RC1RG_---1RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1371_23 : ~halts (TM_from_str "1RB1RA_1RC1LF_1LD1RF_0RA0LE_1RD0LC_1LE0RG_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC1RF_1RD1LF_0LA0RE_1LD0RC_1RE0LG_---1LE") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_1371_24 : ~halts (TM_from_str "1RB1RA_1RC1LG_1LD0LD_1RE0LC_1LE0RF_1RG1LC_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC1RG_1RD0RD_1LE0RC_1RE0LF_1LG1RC_---0LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
