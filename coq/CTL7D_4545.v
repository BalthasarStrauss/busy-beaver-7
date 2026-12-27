(* CTL7D_4545.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4545) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4545_00 : ~halts (TM_from_str "1RB0LA_1RC1LA_1RD0LB_1RE1LG_1LB0RF_0RF0RD_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1RA_1LD0RB_1LE1RG_1RB0LF_0LF0LD_---0RA") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4545_01 : ~halts (TM_from_str "1RB0LB_1LC1RD_0RD0LC_1RA0RE_1RF---_1LG1LB_0LD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LD_0LD0RC_1LA0LE_1LF---_1RG1RB_0RD0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4545_02 : ~halts (TM_from_str "1RB0LB_1RC0LF_0RD---_1LC1RE_1LF1RG_0LA1LA_0RG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RF_0LD---_1RC1LE_1RF1LG_0RA1RA_0LG0LC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4545_03 : ~halts (TM_from_str "1RB0LC_0LA0RF_1LD1LC_1LE1RG_1LA0RD_0LE0RE_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RA0LF_1RD1RC_1RE1LG_1RA0LD_0RE0LE_---1LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4545_04 : ~halts (TM_from_str "1RB0LC_0RC0LG_1RD1LE_1LC1RF_1RA0LB_0RF0RB_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0RG_1LD1RE_1RC1LF_1LA0RB_0LF0LB_0RE---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4545_05 : ~halts (TM_from_str "1RB0LC_1LA0LD_1LD0LA_1RE0LB_0RC0RF_0RG---_0RG1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0RD_1RD0RA_1LE0RB_0LC0LF_0LG---_0LG1LC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4545_06 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LA---_0RD0RE_1LF0LB_0LF1LG_1LC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LD_1RA---_0LD0LE_1RF0RB_0RF1RG_1RC0RG") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4545_07 : ~halts (TM_from_str "1RB0LC_1RC0LD_0RD0LF_1RE1LA_1LD1RG_0LA---_0RG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0RD_0LD0RF_1LE1RA_1RD1LG_0RA---_0LG0LC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4545_08 : ~halts (TM_from_str "1RB0LC_1RC0RD_1LD1LE_1RF0RE_0RG1LC_0RB1RG_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LD_1RD1RE_1LF0LE_0LG1RC_0LB1LG_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4545_09 : ~halts (TM_from_str "1RB0LD_0LC1RF_0RD0LC_1LE0LG_1LF0RD_1LA0RB_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC1LF_0LD0RC_1RE0RG_1RF0LD_1RA0LB_1RC---") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4545_10 : ~halts (TM_from_str "1RB0LD_0RC0RB_0LD0RF_1LE---_0LA1LD_1LA0LG_1LG0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LB_0RD0LF_1RE---_0RA1RD_1RA0RG_1RG0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4545_11 : ~halts (TM_from_str "1RB0LD_1LC0RA_0RE1LA_1LA0LC_1RF0RG_1LD1RE_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LA_0LE1RA_1RA0RC_1LF0LG_1RD1LE_1RE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4545_12 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA0LE_0LD1LE_0LC1RF_0RF0RG_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LB_1RA0RE_0RD1RE_0RC1LF_0LF0LG_1LC---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4545_13 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LA0LG_0LD1LE_1LC0LE_0RF1RC_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LF_1RA0RG_0RD1RE_1RC0RE_0LF1LC_---1RA") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4545_14 : ~halts (TM_from_str "1RB0LD_1RC1RA_1LD---_1LA0RE_1RD1LF_0LG0LA_1LE0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LA_1RD---_1RA0LE_1LD1RF_0RG0RA_1RE0RF") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4545_15 : ~halts (TM_from_str "1RB0LE_0LC0RF_1LC1LD_1LE0LF_0RA0LG_1RD0RB_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC0LF_1RC1RD_1RE0RF_0LA0RG_1LD0LB_1RD---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4545_16 : ~halts (TM_from_str "1RB0LE_0LC1RE_1LA1LD_1LC1RE_1LB1RF_0RG0RE_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC1LE_1RA1RD_1RC1LE_1RB1LF_0LG0LE_---0LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4545_17 : ~halts (TM_from_str "1RB0LE_0RC1LC_1RD1LA_1RE1RE_1RF0LG_1LF0LB_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1RC_1LD1RA_1LE1LE_1LF0RG_1RF0RB_---0LD") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4545_18 : ~halts (TM_from_str "1RB0LE_0RC1LG_1RD0LC_1LA0LG_1RF---_0RF0RD_0LE1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1RG_1LD0RC_1RA0RG_1LF---_0LF0LD_0RE1RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4545_19 : ~halts (TM_from_str "1RB0LE_1LC1RC_1LA0RD_1RG1LA_0LF1LE_1RB1LG_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LC_1RA0LD_1LG1RA_0RF1RE_1LB1RG_---1RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4545_20 : ~halts (TM_from_str "1RB0LE_1LC1RD_0RD1LD_1LA0RB_0LE1LF_0LG0LF_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LD_0LD1RD_1RA0LB_0RE1RF_0RG0RF_0LD---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4545_21 : ~halts (TM_from_str "1RB0LE_1LC1RG_0RG1RD_---1LE_0LE1LF_0LC0LF_1LA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LG_0LG1LD_---1RE_0RE1RF_0RC0RF_1RA0LB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4545_22 : ~halts (TM_from_str "1RB0LE_1RC0RD_1LD---_1RG0RA_0RF1LE_1LC1RA_0RE1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LD_1RD---_1LG0LA_0LF1RE_1RC1LA_0LE1LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4545_23 : ~halts (TM_from_str "1RB0LF_0LC1RD_1LE1LA_0RC1RF_0LF---_0RG0LG_1RD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC1LD_1RE1RA_0LC1LF_0RF---_0LG0RG_1LD0RC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4545_24 : ~halts (TM_from_str "1RB0LF_0RC1RE_1LD0LG_0LD1LA_0RE0RB_1LG0LF_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LE_1RD0RG_0RD1RA_0LE0LB_1RG0RF_1RA---") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
