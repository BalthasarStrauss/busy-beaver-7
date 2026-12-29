(* CTL7D_6539.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6539) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6539_00 : ~halts (TM_from_str "1RB1LA_1RC1LG_1RD0RA_1RE---_1LF1RE_1LB0LF_1LA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1RG_1LD0LA_1LE---_1RF1LE_1RB0RF_1RA0LF") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6539_01 : ~halts (TM_from_str "1RB1LB_1RC1LA_1LC0RD_0RG1LE_0LF---_0LD0LB_1RB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC1RA_1RC0LD_0LG1RE_0RF---_0RD0RB_1LB1LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6539_02 : ~halts (TM_from_str "1RB1LC_1LC0LC_1RD0LB_0RF1RE_0RD1RE_1RG---_1RB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0RC_1LD0RB_0LF1LE_0LD1LE_1LG---_1LB0LA") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6539_03 : ~halts (TM_from_str "1RB1LC_1LC0RC_1RE0LD_1LA1LD_1RF1LE_0LC0RG_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LC_1LE0RD_1RA1RD_1LF1RE_0RC0LG_---0LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6539_04 : ~halts (TM_from_str "1RB1LC_1LC0RF_1LD0LC_1RE1RG_0LA0LB_1RD---_0RB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LF_1RD0RC_1LE1LG_0RA0RB_1LD---_0LB0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6539_05 : ~halts (TM_from_str "1RB1LC_1RC1RF_1LA1RD_0RB0LE_1RG0LC_0RG0LA_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1LF_1RA1LD_0LB0RE_1LG0RC_0LG0RA_0LD---") (RWL_mod_FAR 20000 10000 2 3200 2 3 3 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6539_06 : ~halts (TM_from_str "1RB1LD_0LC0RF_1LE0LD_0LC1LC_0RB0LG_1RA1RF_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC0LF_1RE0RD_0RC1RC_0LB0RG_1LA1LF_---0LD") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6539_07 : ~halts (TM_from_str "1RB1LD_1LC0LA_0RD1LC_---0LE_1LF0RG_1RG0LF_1LB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0RA_0LD1RC_---0RE_1RF0LG_1LG0RF_1RB0LE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6539_08 : ~halts (TM_from_str "1RB1LD_1RC0RE_1LD0RG_1LA0LA_1LF1RE_0LD1RB_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LE_1RD0LG_1RA0RA_1RF1LE_0RD1LB_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6539_09 : ~halts (TM_from_str "1RB1LD_1RC1RG_0LD0LF_---1LE_1LB0LE_1RA0RA_0RF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LG_0RD0RF_---1RE_1RB0RE_1LA0LA_0LF0RD") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6539_10 : ~halts (TM_from_str "1RB1LE_0RC1LG_1RD0LB_1RE1RG_1LF1RB_0LC1LF_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1RG_1LD0RB_1LE1LG_1RF1LB_0RC1RF_---0RA") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6539_11 : ~halts (TM_from_str "1RB1LE_1LC---_0RF1RD_0RG0LA_1LC0LE_1LF1RC_1LB0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC---_0LF1LD_0LG0RA_1RC0RE_1RF1LC_1RB0LB") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6539_12 : ~halts (TM_from_str "1RB1LE_1RC0LF_0RD1RB_1RE---_0LA1LE_0RB1RG_0RF1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0RF_0LD1LB_1LE---_0RA1RE_0LB1LG_0LF1LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6539_13 : ~halts (TM_from_str "1RB1LE_1RC1RD_1LB0LF_0RF0LA_1LB0LE_1LE0RG_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LD_1RB0RF_0LF0RA_1RB0RE_1RE0LG_1LB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6539_14 : ~halts (TM_from_str "1RB1LF_0LC0RC_1LE1RD_0RC1RA_1LD0LG_1LB0RE_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC0LC_1RE1LD_0LC1LA_1RD0RG_1RB0LE_0RF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6539_15 : ~halts (TM_from_str "1RB1LF_0RC1LB_1RD0RF_1LE0LE_1RA0LD_0LB0RG_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1RB_1LD0LF_1RE0RE_1LA0RD_0RB0LG_---1LE") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6539_16 : ~halts (TM_from_str "1RB1LF_1LB0LC_1LD0RE_1RE0LD_0LA0RC_1RC0LG_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RB0RC_1RD0LE_1LE0RD_0RA0LC_1LC0RG_---0RD") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6539_17 : ~halts (TM_from_str "1RB1LF_1LC0RC_1RD1LA_0RE1RG_1RA---_0LA1RC_1RB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LC_1LD1RA_0LE1LG_1LA---_0RA1LC_1LB0RB") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6539_18 : ~halts (TM_from_str "1RB1LF_1RC1RF_1RD0LA_0RE0RC_1LA1RB_1LG1LC_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LF_1LD0RA_0LE0LC_1RA1LB_1RG1RC_---1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6539_19 : ~halts (TM_from_str "1RB1LG_0RC0RA_0RD0RC_1RE0LF_1LF---_1LF0LG_0LG1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0LA_0LD0LC_1LE0RF_1RF---_1RF0RG_0RG1RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6539_20 : ~halts (TM_from_str "1RB1LG_1LC0LC_0RD1LB_0RE1RD_1LA1RF_1RE0RG_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0RC_0LD1RB_0LE1LD_1RA1LF_1LE0LG_---1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6539_21 : ~halts (TM_from_str "1RB1RA_0RC1RE_0LD---_1LE0RF_1LG1RD_1LC0RE_0RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC1LE_0RD---_1RE0LF_1RG1LD_1RC0LE_0LA0RG") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6539_22 : ~halts (TM_from_str "1RB1RA_1LC0LF_0LD1LD_1RE0LB_1LC0RA_1LG1RD_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0RF_0RD1RD_1LE0RB_1RC0LA_1RG1LD_---0RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6539_23 : ~halts (TM_from_str "1RB1RA_1LC0RF_0LE0RD_0RA1LB_1LA1LG_1RD1RB_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LF_0RE0LD_0LA1RB_1RA1RG_1LD1LB_1RD---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6539_24 : ~halts (TM_from_str "1RB1RD_1RC0LA_0LA1LE_1LC0RF_0LD1LA_---0RG_0RG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RA_0RA1RE_1RC0LF_0RD1RA_---0LG_0LG0LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
