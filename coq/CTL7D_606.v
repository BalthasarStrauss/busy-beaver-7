(* CTL7D_606.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 606) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_606_00 : ~halts (TM_from_str "1RB0LD_1RC0LC_1LA0RG_---0LE_1LF1LE_0LA1RA_0RF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0RC_1RA0LG_---0RE_1RF1RE_0RA1LA_0LF1RG") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_606_01 : ~halts (TM_from_str "1RB0LD_1RC0LE_1LD0RE_1RA0LA_1RF0RG_0LE1RC_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0RE_1RD0LE_1LA0RA_1LF0LG_0RE1LC_0RD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_606_02 : ~halts (TM_from_str "1RB0LD_1RC0LF_0LD0RA_1LF1LE_---1LA_1RD0LG_1RA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0RF_0RD0LA_1RF1RE_---1RA_1LD0RG_1LA1RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_606_03 : ~halts (TM_from_str "1RB0LD_1RC0RA_0LA1RG_1RF1LE_1LD1LA_1RA0LA_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LA_0RA1LG_1LF1RE_1RD1RA_1LA0RA_---1LC") (RWL_mod_FAR 40000 20000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_606_04 : ~halts (TM_from_str "1RB0LD_1RC0RA_1LA0RC_1LA0LE_1LF0RB_0LG1RA_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LA_1RA0LC_1RA0RE_1RF0LB_0RG1LA_1LA---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_606_05 : ~halts (TM_from_str "1RB0LD_1RC0RA_1LA0RF_1RB1LE_0LD1RG_0RG1LA_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LA_1RA0LF_1LB1RE_0RD1LG_0LG1RA_---1RD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_606_06 : ~halts (TM_from_str "1RB0LD_1RC0RA_1LD0RB_1LA0LE_0LC1LF_1LA0LG_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LA_1RD0LB_1RA0RE_0RC1RF_1RA0RG_1RB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_606_07 : ~halts (TM_from_str "1RB0LD_1RC0RA_1LD0RE_1LA0LA_0RF1RG_1RA1RF_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LA_1RD0LE_1RA0RA_0LF1LG_1LA1LF_1LD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_606_08 : ~halts (TM_from_str "1RB0LD_1RC0RA_1LD0RE_1LA0LA_1RF1RA_1RG1LB_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LA_1RD0LE_1RA0RA_1LF1LA_1LG1RB_0LD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_606_09 : ~halts (TM_from_str "1RB0LD_1RC0RA_1LD1RF_1LA0LE_0LG1LD_0RD0RA_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LA_1RD1LF_1RA0RE_0RG1RD_0LD0LA_---0RF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_606_10 : ~halts (TM_from_str "1RB0LD_1RC0RA_1RD0LE_1LE1RG_0LF0LF_1LA1LC_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LA_1LD0RE_1RE1LG_0RF0RF_1RA1RC_0LF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_606_11 : ~halts (TM_from_str "1RB0LD_1RC0RB_0LA0RC_1LF0RE_0RF---_1LA0LG_1RC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LB_0RA0LC_1RF0LE_0LF---_1RA0RG_1LC0RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_606_12 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA0RA_1LA1LE_1LF1LG_0LD0LF_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LB_1RA0LA_1RA1RE_1RF1RG_0RD0RF_0RE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_606_13 : ~halts (TM_from_str "1RB0LD_1RC0RB_1RD1LF_1LA0LE_0RF0LF_0LC0RG_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LB_1LD1RF_1RA0RE_0LF0RF_0RC0LG_---1LB") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_606_14 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA1RF_0LG0LE_1RA1LD_0RE---_0RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LE_1RA1LF_0RG0RE_1LA1RD_0LE---_0LA0RC") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_606_15 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA1RF_0LG0LE_1RA1LD_0RE---_0RB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LE_1RA1LF_0RG0RE_1LA1RD_0LE---_0LB0RC") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_606_16 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LD---_1LA0LA_1RF1RG_1RG0RA_1LF0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LE_1RD---_1RA0RA_1LF1LG_1LG0LA_1RF0LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_606_17 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LD0RA_0LG1LB_0RA0LF_1LE---_1LA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LE_1RD0LA_0RG1RB_0LA0RF_1RE---_1RA1LG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_606_18 : ~halts (TM_from_str "1RB0LD_1RC0RG_0RD1RA_1LE0LB_1RF0LA_1RD1LD_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LG_0LD1LA_1RE0RB_1LF0RA_1LD1RD_1LE---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_606_19 : ~halts (TM_from_str "1RB0LD_1RC1RB_0LA0RF_0LE1LD_1LF1LG_1LA1RF_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LB_0RA0LF_0RE1RD_1RF1RG_1RA1LF_---0LD") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_606_20 : ~halts (TM_from_str "1RB0LD_1RC1RB_1LA0RB_1LE1LE_0LA0LF_0LG1LD_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LB_1RA0LB_1RE1RE_0RA0RF_0RG1RD_---1RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_606_21 : ~halts (TM_from_str "1RB0LD_1RC1RB_1LD0RA_1RB1LE_0LF1LA_1LB1LG_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LB_1RD0LA_1LB1RE_0RF1RA_1RB1RG_---1LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_606_22 : ~halts (TM_from_str "1RB0LD_1RC1RB_1LD0RF_1RE0LA_0LF1RC_1RE1RG_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LB_1RD0LF_1LE0RA_0RF1LC_1LE1LG_1RB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_606_23 : ~halts (TM_from_str "1RB0LD_1RC1RB_1LD0RF_1RE0LA_1LB0LB_1RE0RG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LB_1RD0LF_1LE0RA_1RB0RB_1LE0LG_0RD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_606_24 : ~halts (TM_from_str "1RB0LD_1RC1RB_1RD0RF_1LE0RE_0LG0LF_1LA1RF_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LB_1LD0LF_1RE0LE_0RG0RF_1RA1LF_0LC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
