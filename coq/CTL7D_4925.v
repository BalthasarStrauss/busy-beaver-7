(* CTL7D_4925.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4925) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4925_00 : ~halts (TM_from_str "1RB1LA_1LC0RE_1RB1LD_1LC0LG_0RF0RA_1RC0RD_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LE_1LB1RD_1RC0RG_0LF0LA_1LC0LD_0RC---") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4925_01 : ~halts (TM_from_str "1RB1LA_1LC0RF_1LD0LB_1LE0LA_1RF1LF_1LG0RA_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LF_1RD0RB_1RE0RA_1LF1RF_1RG0LA_1RC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4925_02 : ~halts (TM_from_str "1RB1LA_1LC0RF_1LD0LB_1LE0LA_1RF1LG_1LB0RA_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LF_1RD0RB_1RE0RA_1LF1RG_1RB0LA_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4925_03 : ~halts (TM_from_str "1RB1LA_1LC0RF_1LD0LB_1LE0LA_1RF1LG_1LB0RA_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LF_1RD0RB_1RE0RA_1LF1RG_1RB0LA_---1LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4925_04 : ~halts (TM_from_str "1RB1LA_1LC0RF_1LD0LB_1LE1LG_1RF---_1LB0RA_0LB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LF_1RD0RB_1RE1RG_1LF---_1RB0LA_0RB1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4925_05 : ~halts (TM_from_str "1RB1LA_1LC0RG_1LD0LB_1LE0LA_1RF1LF_---1RB_1LB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LG_1RD0RB_1RE0RA_1LF1RF_---1LB_1RB0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4925_06 : ~halts (TM_from_str "1RB1LA_1LC1RE_1RD0LC_1LA0LB_1RF1LE_1RB1RG_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC1LE_1LD0RC_1RA0RB_1LF1RE_1LB1LG_---0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4925_07 : ~halts (TM_from_str "1RB1LA_1RC0LE_1RD0LA_1LA0RG_---1LF_1RD1LB_0RC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0RE_1LD0RA_1RA0LG_---1RF_1LD1RB_0LC0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4925_08 : ~halts (TM_from_str "1RB1LA_1RC0LE_1RD1LG_1LA1RG_1RF1LE_0LA0RB_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0RE_1LD1RG_1RA1LG_1LF1RE_0RA0LB_---1LB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4925_09 : ~halts (TM_from_str "1RB1LA_1RC0LF_1RD1RB_1RE0RF_0LA---_0RG1LB_1LE0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0RF_1LD1LB_1LE0LF_0RA---_0LG1RB_1RE0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4925_10 : ~halts (TM_from_str "1RB1LA_1RC0RA_1LD1RC_1LF0LE_1LG1RD_0RA0LD_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LA_1RD1LC_1RF0RE_1RG1LD_0LA0RD_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4925_11 : ~halts (TM_from_str "1RB1LA_1RC0RC_1LD1RB_0LF1LE_0LG0LD_1RA0LC_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LC_1RD1LB_0RF1RE_0RG0RD_1LA0RC_---1RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4925_12 : ~halts (TM_from_str "1RB1LA_1RC0RF_0LD0RE_1RG1LE_1LE0LA_1LE1RD_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LF_0RD0LE_1LG1RE_1RE0RA_1RE1LD_---0LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4925_13 : ~halts (TM_from_str "1RB1LA_1RC0RF_0LD0RE_1RG1LE_1LF0LA_1LF1RD_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LF_0RD0LE_1LG1RE_1RF0RA_1RF1LD_---0LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4925_14 : ~halts (TM_from_str "1RB1LA_1RC0RG_0LC1LD_0LF1LE_0LD1LD_0RA0LE_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LG_0RC1RD_0RF1RE_0RD1RD_0LA0RE_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4925_15 : ~halts (TM_from_str "1RB1LA_1RC1LB_0RD0LF_1RE0LB_0LA1RG_1LC1LF_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1RB_0LD0RF_1LE0RB_0RA1LG_1RC1RF_---1LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4925_16 : ~halts (TM_from_str "1RB1LA_1RC1LD_1LA0RE_1RE0LA_0RF0RD_1LC1RG_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1RD_1RA0LE_1LE0RA_0LF0LD_1RC1LG_---0LC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4925_17 : ~halts (TM_from_str "1RB1LA_1RC1LD_1LD0RE_1RE0LA_1LF1RG_0LC---_0RE1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1RD_1RD0LE_1LE0RA_1RF1LG_0RC---_0LE1LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4925_18 : ~halts (TM_from_str "1RB1LA_1RC1RF_0RD---_1RE0RG_0LA0LF_0LE1LF_1RC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1LF_0LD---_1LE0LG_0RA0RF_0RE1RF_1LC1LG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4925_19 : ~halts (TM_from_str "1RB1LA_1RC1RG_0RD0RC_1LE1RD_1LF0LA_---0LE_1RE1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1LG_0LD0LC_1RE1LD_1RF0RA_---0RE_1LE1RF") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4925_20 : ~halts (TM_from_str "1RB1LB_0LC0LA_1RD0LB_1RE1RF_1RF1RG_1LA1RD_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RC0RA_1LD0RB_1LE1LF_1LF1LG_1RA1LD_0LC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4925_21 : ~halts (TM_from_str "1RB1LB_0RC0LE_1RD1RC_1LA0RA_0LB1LF_1LG1LE_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0RE_1LD1LC_1RA0LA_0RB1RF_1RG1RE_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4925_22 : ~halts (TM_from_str "1RB1LB_0RC0LG_1RD0LE_1LC1RF_1LC0LE_1RA---_1LB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0RG_1LD0RE_1RC1LF_1RC0RE_1LA---_1RB0LF") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4925_23 : ~halts (TM_from_str "1RB1LB_0RC1LG_0LD1LE_1LC1RA_1RF0LA_1LD0RF_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC1RG_0RD1RE_1RC1LA_1LF0RA_1RD0LF_---0LE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4925_24 : ~halts (TM_from_str "1RB1LB_1LA0LC_0RG0RD_1LE0LF_0LF1LB_1RG0LD_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RA0RC_0LG0LD_1RE0RF_0RF1RB_1LG0RD_1LC---") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
