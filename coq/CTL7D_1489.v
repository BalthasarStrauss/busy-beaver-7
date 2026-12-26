(* CTL7D_1489.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1489) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1489_00 : ~halts (TM_from_str "1RB1RC_1RC0LB_0LD1RF_1LE1LD_1RA0LE_---1RG_0RA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0RB_0RD1LF_1RE1RD_1LA0RE_---1LG_0LA1RC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1489_01 : ~halts (TM_from_str "1RB1RC_1RC0LB_0LD1RF_1LE1LD_1RA0LE_---1RG_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0RB_0RD1LF_1RE1RD_1LA0RE_---1LG_0LA1LG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1489_02 : ~halts (TM_from_str "1RB1RC_1RC0LB_1LD0LE_1LB1LD_---0RF_1RG1RA_0LA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0RB_1RD0RE_1RB1RD_---0LF_1LG1LA_0RA1LE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1489_03 : ~halts (TM_from_str "1RB1RC_1RC0LB_1LD0LE_1LB1LD_---0RF_1RG1RA_1LD1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0RB_1RD0RE_1RB1RD_---0LF_1LG1LA_1RD1LE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1489_04 : ~halts (TM_from_str "1RB1RC_1RC0LB_1LD0RF_1RA0LE_0RC0LD_0LG0RG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0RB_1RD0LF_1LA0RE_0LC0RD_0RG0LG_0LD---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1489_05 : ~halts (TM_from_str "1RB1RC_1RC0LB_1LD0RF_1RA0LE_0RC0LD_1RA0RG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0RB_1RD0LF_1LA0RE_0LC0RD_1LA0LG_0LD---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1489_06 : ~halts (TM_from_str "1RB1RC_1RC0LB_1LD0RF_1RA0LE_1RB0LD_1RA0RG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0RB_1RD0LF_1LA0RE_1LB0RD_1LA0LG_0LD---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1489_07 : ~halts (TM_from_str "1RB1RC_1RC0LB_1LD0RF_1RE0LE_1RB0LD_1RA0RG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0RB_1RD0LF_1LE0RE_1LB0RD_1LA0LG_0LD---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1489_08 : ~halts (TM_from_str "1RB1RC_1RC0LB_1LD0RF_1RE0LE_1RB0LD_1RA1RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0RB_1RD0LF_1LE0RE_1LB0RD_1LA1LG_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1489_09 : ~halts (TM_from_str "1RB1RC_1RC0LB_1LD0RF_1RE0LE_1RB0LD_1RA1RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0RB_1RD0LF_1LE0RE_1LB0RD_1LA1LG_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1489_10 : ~halts (TM_from_str "1RB1RC_1RC0LB_1LD0RG_0RF0LE_1RB0LD_0LG---_1RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0RB_1RD0LG_0LF0RE_1LB0RD_0RG---_1LA1LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1489_11 : ~halts (TM_from_str "1RB1RC_1RC0LB_1LD0RG_1RF0LE_1RB0LD_1RB---_1RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0RB_1RD0LG_1LF0RE_1LB0RD_1LB---_1LA1LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1489_12 : ~halts (TM_from_str "1RB1RC_1RC0LB_1LD1RF_1LB0RE_---1LC_0RD1RG_0RB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0RB_1RD1LF_1RB0LE_---1RC_0LD1LG_0LB0LA") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1489_13 : ~halts (TM_from_str "1RB1RC_1RC0LB_1RD1RB_1LE---_0LF0LE_0LG1LF_1RG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0RB_1LD1LB_1RE---_0RF0RE_0RG1RF_1LG0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1489_14 : ~halts (TM_from_str "1RB1RC_1RC0LB_1RD1RB_1LE---_0LF0LE_0RG1LF_1RG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0RB_1LD1LB_1RE---_0RF0RE_0LG1RF_1LG0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1489_15 : ~halts (TM_from_str "1RB1RC_1RC0LC_1LD1RF_0LA1LE_1LA1LD_0RG0RB_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0RC_1RD1LF_0RA1RE_1RA1RD_0LG0LB_---0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1489_16 : ~halts (TM_from_str "1RB1RC_1RC0LD_0RD0LB_1LE1RG_0LF---_1LA0LF_1LC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0RD_0LD0RB_1RE1LG_0RF---_1RA0RF_1RC1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_1489_17 : ~halts (TM_from_str "1RB1RC_1RC0LD_1LB0RE_0LA1LD_1RF1RG_---1LC_0RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0RD_1RB0LE_0RA1RD_1LF1LG_---1RC_0LA1LE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1489_18 : ~halts (TM_from_str "1RB1RC_1RC0LD_1LB0RE_1LG1LB_0RF---_0RD1RA_1RF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0RD_1RB0LE_1RG1RB_0LF---_0LD1LA_1LF0RC") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1489_19 : ~halts (TM_from_str "1RB1RC_1RC0LD_1LB0RE_1LG1LB_0RF---_0RD1RA_1RF1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0RD_1RB0LE_1RG1RB_0LF---_0LD1LA_1LF1RA") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1489_20 : ~halts (TM_from_str "1RB1RC_1RC0LD_1LB1RE_0LA1LD_0RF1RG_---1RA_0LC1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0RD_1RB1LE_0RA1RD_0LF1LG_---1LA_0RC1RF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1489_21 : ~halts (TM_from_str "1RB1RC_1RC0LD_1LB1RE_0LA1LD_0RF1RG_---1RA_0LC1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0RD_1RB1LE_0RA1RD_0LF1LG_---1LA_0RC1LC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1489_22 : ~halts (TM_from_str "1RB1RC_1RC0LD_1LB1RE_1LB1LD_0RG1RF_0LC1RC_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0RD_1RB1LE_1RB1RD_0LG1LF_0RC1LC_---1LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1489_23 : ~halts (TM_from_str "1RB1RC_1RC0LD_1LD0RA_0RF1LE_1LB1LF_0RF0LG_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0RD_1RD0LA_0LF1RE_1RB1RF_0LF0RG_1LB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1489_24 : ~halts (TM_from_str "1RB1RC_1RC0LD_1LD0RA_0RF1LE_1LB1LF_1RA1LG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0RD_1RD0LA_0LF1RE_1RB1RF_1LA1RG_1LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
