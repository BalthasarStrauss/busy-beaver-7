(* CTL7D_1299.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1299) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1299_00 : ~halts (TM_from_str "1RB1LG_1RC0RA_1LD1RE_1LE0LE_0RF0LD_1LG1RG_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0LA_1RD1LE_1RE0RE_0LF0RD_1RG1LG_1LB---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1299_01 : ~halts (TM_from_str "1RB1LG_1RC0RA_1RD0LE_0LE0RB_0LF1LC_---0LA_1RB1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0LA_1LD0RE_0RE0LB_0RF1RC_---0RA_1LB1LC") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1299_02 : ~halts (TM_from_str "1RB1LG_1RC0RA_1RD0LF_0RE0LB_1RF1RA_1LC0LC_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0LA_1LD0RF_0LE0RB_1LF1LA_1RC0RC_0LB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1299_03 : ~halts (TM_from_str "1RB1LG_1RC0RA_1RD0RF_0LE---_0RC1RF_1LA0LG_1RE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0LA_1LD0LF_0RE---_0LC1LF_1RA0RG_1LE0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1299_04 : ~halts (TM_from_str "1RB1LG_1RC0RB_1LD0LA_0LE1LD_0LF---_1RA0LF_1LG1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0LB_1RD0RA_0RE1RD_0RF---_1LA0RF_1RG1RF") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1299_05 : ~halts (TM_from_str "1RB1LG_1RC0RB_1LD0LA_0RA1LE_0RC0LF_0LD---_1LG1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0LB_1RD0RA_0LA1RE_0LC0RF_0RD---_1RG1RF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1299_06 : ~halts (TM_from_str "1RB1LG_1RC0RB_1LD0LF_0LA0LE_1RE1LD_1LC0RA_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0LB_1RD0RF_0RA0RE_1LE1RD_1RC0LA_0LC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1299_07 : ~halts (TM_from_str "1RB1LG_1RC0RB_1LD0RA_1LE0LC_1RF1RE_0LA0LF_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0LB_1RD0LA_1RE0RC_1LF1LE_0RA0RF_1LC---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1299_08 : ~halts (TM_from_str "1RB1LG_1RC0RB_1RD0LA_0LE0RF_0RA1LD_---0LD_1RA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0LB_1LD0RA_0RE0LF_0LA1RD_---0RD_1LA1RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1299_09 : ~halts (TM_from_str "1RB1LG_1RC0RB_1RD1RE_1LE1LD_0LF0LD_1LA0RA_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0LB_1LD1LE_1RE1RD_0RF0RD_1RA0LA_1RE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1299_10 : ~halts (TM_from_str "1RB1LG_1RC0RC_0LD0RF_0RA0LE_1LC1LE_1RG1RC_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0LC_0RD0LF_0LA0RE_1RC1RE_1LG1LC_0LD---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1299_11 : ~halts (TM_from_str "1RB1LG_1RC0RC_0LD1RB_0RE1LD_1RF0LC_0RA---_1LA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0LC_0RD1LB_0LE1RD_1LF0RC_0LA---_1RA1RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1299_12 : ~halts (TM_from_str "1RB1LG_1RC0RC_0LD1RB_0RE1LD_1RF0LC_0RA---_1LA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0LC_0RD1LB_0LE1RD_1LF0RC_0LA---_1RA1RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1299_13 : ~halts (TM_from_str "1RB1LG_1RC0RC_0LD1RB_0RE1LD_1RF0LC_0RA---_1LA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0LC_0RD1LB_0LE1RD_1LF0RC_0LA---_1RA1LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1299_14 : ~halts (TM_from_str "1RB1LG_1RC0RC_0RD1RC_1RE0LG_1RF0RG_1RG---_1LD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0LC_0LD1LC_1LE0RG_1LF0LG_1LG---_1RD1RA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1299_15 : ~halts (TM_from_str "1RB1LG_1RC0RC_1LD0LF_0LA0LE_0LA0LC_0RA0RF_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0LC_1RD0RF_0RA0RE_0RA0RC_0LA0LF_1LE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1299_16 : ~halts (TM_from_str "1RB1LG_1RC0RC_1LD0LF_1LE1LE_0LA1LD_0LF0RA_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0LC_1RD0RF_1RE1RE_0RA1RD_0RF0LA_0RD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1299_17 : ~halts (TM_from_str "1RB1LG_1RC0RC_1LD0RA_0LE0RE_1LB1LF_1LC---_0LA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0LC_1RD0LA_0RE0LE_1RB1RF_1RC---_0RA1RA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1299_18 : ~halts (TM_from_str "1RB1LG_1RC0RC_1LD0RG_1LA0LE_---0LF_1LG1LC_1RB1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0LC_1RD0LG_1RA0RE_---0RF_1RG1RC_1LB1LD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1299_19 : ~halts (TM_from_str "1RB1LG_1RC0RC_1LD1RA_1LE0LD_0LF0LB_1RA0LG_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0LC_1RD1LA_1RE0RD_0RF0RB_1LA0RG_---0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1299_20 : ~halts (TM_from_str "1RB1LG_1RC0RC_1LD1RF_1RA0LE_1RB0LD_0LG0RA_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0LC_1RD1LF_1LA0RE_1LB0RD_0RG0LA_---0LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1299_21 : ~halts (TM_from_str "1RB1LG_1RC0RC_1RD0RB_1LE1LF_1LG0LD_1RA0LF_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0LC_1LD0LB_1RE1RF_1RG0RD_1LA0RF_---1LF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1299_22 : ~halts (TM_from_str "1RB1LG_1RC0RD_0LD1RA_1LF0RE_1LD0RF_0LA0RC_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0LD_0RD1LA_1RF0LE_1RD0LF_0RA0LC_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1299_23 : ~halts (TM_from_str "1RB1LG_1RC0RD_0RD0RG_0RE0LF_1LF1RB_1RA0LF_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0LD_0LD0LG_0LE0RF_1RF1LB_1LA0RF_---0RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_1299_24 : ~halts (TM_from_str "1RB1LG_1RC0RD_1LB0RB_1RE1LD_---0RF_1LG1LA_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0LD_1RB0LB_1LE1RD_---0LF_1RG1RA_0RA1RG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
