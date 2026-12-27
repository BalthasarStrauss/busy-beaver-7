(* CTL7D_2953.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2953) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2953_00 : ~halts (TM_from_str "1RB---_1LC1RC_0LF0RD_1LE1RE_0RB0RA_1LG0RB_1RE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LC_0RF0LD_1RE1LE_0LB0LA_1RG0LB_1LE0RC") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2953_01 : ~halts (TM_from_str "1RB---_1LC1RE_0LD0LC_1RD1LB_1LC0RF_1RA1RG_0RB0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LE_0RD0RC_1LD1RB_1RC0LF_1LA1LG_0LB0LC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2953_02 : ~halts (TM_from_str "1RB---_1LC1RE_1RG0LD_1RA0LF_1LC0RC_0LE0RF_1LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LE_1LG0RD_1LA0RF_1RC0LC_0RE0LF_1RD0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2953_03 : ~halts (TM_from_str "1RB---_1LC1RF_0LE1LD_1LC0LC_0RA0LC_1RB0RG_0RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_0RE1RD_1RC0RC_0LA0RC_1LB0LG_0LA0RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2953_04 : ~halts (TM_from_str "1RB---_1LC1RF_0LE1LD_1LC0LC_0RA0LG_0RC0RE_0LB1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_0RE1RD_1RC0RC_0LA0RG_0LC0LE_0RB1RB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2953_05 : ~halts (TM_from_str "1RB---_1LC1RF_1LD1LC_0LE0LD_1RE1LB_1RA0RG_0LB1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_1RD1RC_0RE0RD_1LE1RB_1LA0LG_0RB1LB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2953_06 : ~halts (TM_from_str "1RB---_1LC1RF_1LG1LD_1RE0RG_1RA0RF_1RB0LE_1RD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_1RG1RD_1LE0LG_1LA0LF_1LB0RE_1LD0RC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2953_07 : ~halts (TM_from_str "1RB---_1LC1RG_1LD0LC_0LE0LD_0RF0LB_1RF1LB_1RA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LG_1RD0RC_0RE0RD_0LF0RB_1LF1RB_1LA0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2953_08 : ~halts (TM_from_str "1RB---_1LC1RG_1RB0LD_0LE0LF_1RA1LG_0RG0LB_0RC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LG_1LB0RD_0RE0RF_1LA1RG_0LG0RB_0LC0LE") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2953_09 : ~halts (TM_from_str "1RB---_1LC1RG_1RD0LC_1LE0RB_1RA0LF_1LC0LE_1RA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LG_1LD0RC_1RE0LB_1LA0RF_1RC0RE_1LA1RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2953_10 : ~halts (TM_from_str "1RB---_1LC1RG_1RE0LD_1RC0LC_0RB0RF_0RG1RC_0LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LG_1LE0RD_1LC0RC_0LB0LF_0LG1LC_0RG1LA") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2953_11 : ~halts (TM_from_str "1RB---_1RC0LA_1LD0LG_0RF1LE_0LF0LC_0RB1LB_1LD1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RA_1RD0RG_0LF1RE_0RF0RC_0LB1RB_1RD1LF") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2953_12 : ~halts (TM_from_str "1RB---_1RC0LB_0RD0RE_1LE1RC_0LF0RG_1LB0LC_1RA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RB_0LD0LE_1RE1LC_0RF0LG_1RB0RC_1LA1LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2953_13 : ~halts (TM_from_str "1RB---_1RC0LC_1LB0LD_0LB1RE_1RF---_0RG0RA_0RB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RC_1RB0RD_0RB1LE_1LF---_0LG0LA_0LB1LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2953_14 : ~halts (TM_from_str "1RB---_1RC0LC_1LD0RE_1LF0LC_1RC1RG_1LB0LG_0LC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RC_1RD0LE_1RF0RC_1LC1LG_1RB0RG_0RC1LA") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2953_15 : ~halts (TM_from_str "1RB---_1RC0LD_0RD0LF_1LE1RG_1LC0LE_0LE1LA_0RB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RD_0LD0RF_1RE1LG_1RC0RE_0RE1RA_0LB0LF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2953_16 : ~halts (TM_from_str "1RB---_1RC0LE_1LD0RD_1RF1LB_0LF0LB_1RA0LG_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RE_1RD0LD_1LF1RB_0RF0RB_1LA0RG_---1LB") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2953_17 : ~halts (TM_from_str "1RB---_1RC0LE_1RD0RB_1LE0RF_1LB0LB_1RG1RA_1RB1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RE_1LD0LB_1RE0LF_1RB0RB_1LG1LA_1LB1LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_2953_18 : ~halts (TM_from_str "1RB---_1RC0LE_1RD1LD_1LB0LF_1RF0LD_1RG0RA_0RD1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RE_1LD1RD_1RB0RF_1LF0RD_1LG0LA_0LD1LE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2953_19 : ~halts (TM_from_str "1RB---_1RC0LF_0RD0RC_1RE1LB_1LF1RA_1LB0LG_0LF0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RF_0LD0LC_1LE1RB_1RF1LA_1RB0RG_0RF0RF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2953_20 : ~halts (TM_from_str "1RB---_1RC0LF_1LD0RF_1RE0LE_1RB0LD_0RG1RA_1LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RF_1RD0LF_1LE0RE_1LB0RD_0LG1LA_1RA0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2953_21 : ~halts (TM_from_str "1RB---_1RC0RC_1LD0LF_1LF0LE_0RA0RB_1RG1LC_0RD1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LC_1RD0RF_1RF0RE_0LA0LB_1LG1RC_0LD1LE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2953_22 : ~halts (TM_from_str "1RB---_1RC0RC_1RD0LG_1LE0RG_0LF0LE_1RF0LG_1LF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LC_1LD0RG_1RE0LG_0RF0RE_1LF0RG_1RF0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2953_23 : ~halts (TM_from_str "1RB---_1RC0RE_1LD0LC_1RB0LC_1RF0RG_0LG0RA_1LC1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LE_1RD0RC_1LB0RC_1LF0LG_0RG0LA_1RC1LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2953_24 : ~halts (TM_from_str "1RB---_1RC0RG_0RD0RA_1LE1RF_0LF0LD_1LB0LE_1RC0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_0LD0LA_1RE1LF_0RF0RD_1RB0RE_1LC0LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
