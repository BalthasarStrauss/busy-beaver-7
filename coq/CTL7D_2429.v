(* CTL7D_2429.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2429) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2429_00 : ~halts (TM_from_str "1RB0LA_0RC1LB_1LD1RF_1RE0LD_1LB0LC_1RG1LA_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1RB_1RD1LF_1LE0RD_1RB0RC_1LG1RA_1LC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2429_01 : ~halts (TM_from_str "1RB0LA_1LC0RC_1RD1LA_1RE0RB_1RA1RF_0RG1LF_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LC_1LD1RA_1LE0LB_1LA1LF_0LG1RF_---1RE") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2429_02 : ~halts (TM_from_str "1RB0LA_1LC0RF_0RE0LD_0LC0LG_1RA0RF_1RC---_0LA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LF_0LE0RD_0RC0RG_1LA0LF_1LC---_0RA0RA") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_2429_03 : ~halts (TM_from_str "1RB0LA_1LC1RA_0LE0LD_0LC0LD_1RE0RF_0RG0RC_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1LA_0RE0RD_0RC0RD_1LE0LF_0LG0LC_1LA---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2429_04 : ~halts (TM_from_str "1RB0LA_1LC1RA_1LG0LD_0LE0RE_1RF1LB_0RA1RF_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1LA_1RG0RD_0RE0LE_1LF1RB_0LA1LF_0LC---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2429_05 : ~halts (TM_from_str "1RB0LA_1LC1RE_1LG1LD_1LA0RA_1RF0RB_1LG1LB_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1LE_1RG1RD_1RA0LA_1LF0LB_1RG1RB_---0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2429_06 : ~halts (TM_from_str "1RB0LA_1RC---_1LD0RE_0LE1LD_0RB1RF_1RA0RG_1RC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC---_1RD0LE_0RE1RD_0LB1LF_1LA0LG_1LC1LG") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2429_07 : ~halts (TM_from_str "1RB0LA_1RC0LA_0RD1RG_1RE0RA_0RF---_1LG0LF_1LA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0RA_0LD1LG_1LE0LA_0LF---_1RG0RF_1RA1RF") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2429_08 : ~halts (TM_from_str "1RB0LA_1RC0RA_1LD0RD_0RG1RE_1RF1LF_1RG0LE_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LA_1RD0LD_0LG1LE_1LF1RF_1LG0RE_---1RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2429_09 : ~halts (TM_from_str "1RB0LA_1RC0RA_1RD1RE_0LC0RG_1LF0LF_1RB0LE_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LA_1LD1LE_0RC0LG_1RF0RF_1LB0RE_0LC---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2429_10 : ~halts (TM_from_str "1RB0LA_1RC1RG_1LD1RA_1RE0LD_1LF0RC_1LD0LF_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LG_1RD1LA_1LE0RD_1RF0LC_1RD0RF_1RA---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2429_11 : ~halts (TM_from_str "1RB0LB_0LC0RD_---1LA_1RE1LG_1RF1RB_1LD1LF_0LD0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC0LD_---1RA_1LE1RG_1LF1LB_1RD1RF_0RD0LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2429_12 : ~halts (TM_from_str "1RB0LB_0LC0RE_1LD1LC_1LA0RD_0LD1RF_0RD0RG_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC0LE_1RD1RC_1RA0LD_0RD1LF_0LD0LG_1LD---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2429_13 : ~halts (TM_from_str "1RB0LB_0LC0RF_0RA1LD_1LE1LA_0LC1LE_1RG1RC_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC0LF_0LA1RD_1RE1RA_0RC1RE_1LG1LC_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2429_14 : ~halts (TM_from_str "1RB0LB_0LC1RF_0RE1LD_0LE0LA_1RA1LG_1LB0RF_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC1LF_0LE1RD_0RE0RA_1LA1RG_1RB0LF_1LC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2429_15 : ~halts (TM_from_str "1RB0LB_0RC0LA_0LD1RE_1LB1LC_1RF0RA_1RD0RG_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC0RA_0RD1LE_1RB1RC_1LF0LA_1LD0LG_0LB---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2429_16 : ~halts (TM_from_str "1RB0LB_0RC0RB_1LD0LE_0LA0LA_1LE1LF_0LG---_0RA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC0LB_1RD0RE_0RA0RA_1RE1RF_0RG---_0LA1LC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2429_17 : ~halts (TM_from_str "1RB0LB_0RC1LC_1RD0LA_1RE1RF_1LC1RE_1LG0RG_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1RC_1LD0RA_1LE1LF_1RC1LE_1RG0LG_---1RB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2429_18 : ~halts (TM_from_str "1RB0LB_1LB0RC_1LE0LD_1LC1LG_1RE0RF_---1RA_0LD1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RB0LC_1RE0RD_1RC1RG_1LE0LF_---1LA_0RD1RD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2429_19 : ~halts (TM_from_str "1RB0LB_1LC0LF_0RD1LC_1RF0LE_1RC1LA_1LG1RD_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0RF_0LD1RC_1LF0RE_1LC1RA_1RG1LD_---1RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2429_20 : ~halts (TM_from_str "1RB0LB_1LC0RE_1LD1LB_1RB0LF_1RB1RA_0LB0LG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LE_1RD1RB_1LB0RF_1LB1LA_0RB0RG_0RD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2429_21 : ~halts (TM_from_str "1RB0LB_1LC1RB_1RE1LD_0RA1LF_1RB0RC_1LG0LC_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LB_1LE1RD_0LA1RF_1LB0LC_1RG0RC_---1LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2429_22 : ~halts (TM_from_str "1RB0LB_1LC1RD_1LE1LD_0RA0LC_1RF1RG_---1RE_0RC0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LD_1RE1RD_0LA0RC_1LF1LG_---1LE_0LC0LB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_2429_23 : ~halts (TM_from_str "1RB0LB_1RC0RD_1LD0RE_0LA1LC_1LG1RF_1RE0LD_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0LD_1RD0LE_0RA1RC_1RG1LF_1LE0RD_---0LB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2429_24 : ~halts (TM_from_str "1RB0LB_1RC1LB_1RD0RE_1RE1RF_1LE0LA_0RD1RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1RB_1LD0LE_1LE1LF_1RE0RA_0LD1LG_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
