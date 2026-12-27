(* CTL7D_6104.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6104) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6104_00 : ~halts (TM_from_str "1RB0LA_0RC0RG_0LD1RF_1LE1RE_1RD0LA_0RB---_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC0LG_0RD1LF_1RE1LE_1LD0RA_0LB---_1LF---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6104_01 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD0LF_1LE1LF_---1LA_0RG1LG_0LC0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD0RF_1RE1RF_---1RA_0LG1RG_0RC0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6104_02 : ~halts (TM_from_str "1RB0LA_1LC0RF_1LE1LD_0LC1LG_1LF1RA_0RB1RF_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LF_1RE1RD_0RC1RG_1RF1LA_0LB1LF_---0RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6104_03 : ~halts (TM_from_str "1RB0LA_1RC0RF_0LD0LB_0RB1LE_1RG0LA_1RD---_1LA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LF_0RD0RB_0LB1RE_1LG0RA_1LD---_1RA1LE") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6104_04 : ~halts (TM_from_str "1RB0LB_0LC0RE_0RD1LC_1RD0RE_1LF1RG_1LA---_0RF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC0LE_0LD1RC_1LD0LE_1RF1LG_1RA---_0LF0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6104_05 : ~halts (TM_from_str "1RB0LB_0LC0RF_1LD1RD_0RB1LE_1LA1LG_1RB0LE_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC0LF_1RD1LD_0LB1RE_1RA1RG_1LB0RE_0RF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6104_06 : ~halts (TM_from_str "1RB0LB_0LC0RG_1LE1LD_1LC0LA_1LF1LB_1LG---_1RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC0LG_1RE1RD_1RC0RA_1RF1RB_1RG---_1LA0LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6104_07 : ~halts (TM_from_str "1RB0LB_0RC0LF_0RD0LG_1LE0LA_1LF---_1LG1LD_1RC0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC0RF_0LD0RG_1RE0RA_1RF---_1RG1RD_1LC0LB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6104_08 : ~halts (TM_from_str "1RB0LB_0RC0LG_0RD1LA_1RE1RD_1RF---_1LC1LD_0RE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC0RG_0LD1RA_1LE1LD_1LF---_1RC1RD_0LE0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6104_09 : ~halts (TM_from_str "1RB0LB_0RC0RE_1LD---_0LD1RA_1LE0RF_0RB1RG_1RC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC0LE_1RD---_0RD1LA_1RE0LF_0LB1LG_1LC0RE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6104_10 : ~halts (TM_from_str "1RB0LB_0RC0RG_0LD---_0LE0RE_0RF1LE_0RA1LC_1RA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC0LG_0RD---_0RE0LE_0LF1RE_0LA1RC_1LA1RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6104_11 : ~halts (TM_from_str "1RB0LB_1LC1LF_1RE0RD_1RE1RC_1LA1RD_1LG0LA_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1RF_1LE0LD_1LE1LC_1RA1LD_1RG0RA_0LE---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6104_12 : ~halts (TM_from_str "1RB0LC_0LA1LE_1LD1LG_1LA1RF_1LF0RF_1RB1RD_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RA1RE_1RD1RG_1RA1LF_1RF0LF_1LB1LD_---0RE") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6104_13 : ~halts (TM_from_str "1RB0LC_0RC0RA_0LD0RC_1LE1RG_0RB0LF_1LA1LD_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LA_0RD0LC_1RE1LG_0LB0RF_1RA1RD_0RE---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6104_14 : ~halts (TM_from_str "1RB0LC_0RC0RA_0LD1LE_1LE0LF_0RB0LF_1LA1LG_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LA_0RD1RE_1RE0RF_0LB0RF_1RA1RG_1RE---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6104_15 : ~halts (TM_from_str "1RB0LC_0RC0RE_1LD0RB_0LD1RA_1LF1RG_0LE0RC_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LE_1RD0LB_0RD1LA_1RF1LG_0RE0LC_1RD---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6104_16 : ~halts (TM_from_str "1RB0LC_0RC0RG_0RD1LF_1LE1RD_0LE1RA_1LB---_0LC0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LG_0LD1RF_1RE1LD_0RE1LA_1RB---_0RC0LB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6104_17 : ~halts (TM_from_str "1RB0LC_0RC0RG_1LD0LC_1LE0RD_1LA0LF_1LE---_0LA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LG_1RD0RC_1RE0LD_1RA0RF_1RE---_0RA0LB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6104_18 : ~halts (TM_from_str "1RB0LC_1LA0RF_0LD0LB_0RE1LC_0RB---_1RB0RG_1RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LF_0RD0RB_0LE1RC_0LB---_1LB0LG_1LA1LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6104_19 : ~halts (TM_from_str "1RB0LC_1LA0RF_0LD0LB_1RE1LC_0LF---_1RB0RG_0RB1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LF_0RD0RB_1LE1RC_0RF---_1LB0LG_0LB1LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6104_20 : ~halts (TM_from_str "1RB0LC_1LA0RF_0LD0RD_0RE1LG_0RB---_0RA1RF_1LC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LF_0RD0LD_0LE1RG_0LB---_0LA1LF_1RC1RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6104_21 : ~halts (TM_from_str "1RB0LC_1LA1LE_1LD---_1RE0LF_1LG0RF_0LG0RD_0RD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1RE_1RD---_1LE0RF_1RG0LF_0RG0LD_0LD0RB") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6104_22 : ~halts (TM_from_str "1RB0LC_1LA1RA_1RD0LA_0RE1RG_0LB1RF_0RD0RE_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LA_1LD0RA_0LE1LG_0RB1LF_0LD0LE_1RF---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6104_23 : ~halts (TM_from_str "1RB0LC_1LA1RA_1RD0LC_1RE0RF_1LD0LD_1RG0LB_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LA_1LD0RC_1LE0LF_1RD0RD_1LG0RB_0LD---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6104_24 : ~halts (TM_from_str "1RB0LC_1LC0RD_1LF0LD_1LE1LA_0RF---_1LA1LG_0RG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LD_1RF0RD_1RE1RA_0LF---_1RA1RG_0LG0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
