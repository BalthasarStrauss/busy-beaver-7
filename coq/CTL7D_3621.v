(* CTL7D_3621.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3621) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3621_00 : ~halts (TM_from_str "1RB0LG_1RC1LB_0LD0RB_---0RE_1LE0LF_1LB0LA_1LC1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1RB_0RD0LB_---0LE_1RE0RF_1RB0RA_1RC1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3621_01 : ~halts (TM_from_str "1RB0LG_1RC1RB_0LD0RA_---0LE_1LB1LF_1RA0LD_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LB_0RD0LA_---0RE_1RB1RF_1LA0RD_1RA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3621_02 : ~halts (TM_from_str "1RB0LG_1RC1RB_0LD0RA_---1LE_1LB1LF_0LE1LD_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LB_0RD0LA_---1RE_1RB1RF_0RE1RD_1RA1RG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3621_03 : ~halts (TM_from_str "1RB0LG_1RC1RG_1LD0RB_1LE0LE_1LB0LF_1LD---_1LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LG_1RD0LB_1RE0RE_1RB0RF_1RD---_1RA0RC") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_3621_04 : ~halts (TM_from_str "1RB0RA_0LC0RF_1LA1LD_1LE0RG_0LC0LD_1RA0LD_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0LF_1RA1RD_1RE0LG_0RC0RD_1LA0RD_1LA---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3621_05 : ~halts (TM_from_str "1RB0RA_0LC1LD_1RD1LA_1LE0LB_1RF1LD_---0RG_1RC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC1RD_1LD1RA_1RE0RB_1LF1RD_---0LG_1LC0LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3621_06 : ~halts (TM_from_str "1RB0RA_0LC1RG_1RG1RD_1LE0LE_1RF0LD_1RC0RE_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC1LG_1LG1LD_1RE0RE_1LF0RD_1LC0LE_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3621_07 : ~halts (TM_from_str "1RB0RA_0RC0RC_1LD1RF_0LE0LD_1RA0LC_0RE0RG_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC0LC_1RD1LF_0RE0RD_1LA0RC_0LE0LG_1RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3621_08 : ~halts (TM_from_str "1RB0RA_0RC0RE_1LC0RD_1RG0LE_1RF0LD_1LE1RA_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC0LE_1RC0LD_1LG0RE_1LF0RD_1RE1LA_1LB---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3621_09 : ~halts (TM_from_str "1RB0RA_1LC0LA_1RE0LD_0LB0LF_1LB0RF_0RC0LG_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0RA_1LE0RD_0RB0RF_1RB0LF_0LC0RG_1LE---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3621_10 : ~halts (TM_from_str "1RB0RA_1LC0LB_1RD1LB_0RF1RE_1RC1RA_0LB1RG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0RB_1LD1RB_0LF1LE_1LC1LA_0RB1LG_---0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3621_11 : ~halts (TM_from_str "1RB0RA_1LC0RA_1LF0LD_1LE0LC_0LC0LG_1LA1LD_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0LA_1RF0RD_1RE0RC_0RC0RG_1RA1RD_1RD---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3621_12 : ~halts (TM_from_str "1RB0RA_1LC0RA_1LF0LD_1LE1RF_1LF0LG_1RA0LC_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0LA_1RF0RD_1RE1LF_1RF0RG_1LA0RC_1RD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3621_13 : ~halts (TM_from_str "1RB0RA_1LC0RC_1RA0LD_0LE1RF_0LB0LF_1LE0LG_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0LC_1LA0RD_0RE1LF_0RB0RF_1RE0RG_0RF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3621_14 : ~halts (TM_from_str "1RB0RA_1LC0RD_1RA0LD_1RE1LF_1RF---_0RG0RC_1LB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0LD_1LA0RD_1LE1RF_1LF---_0LG0LC_1RB0RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3621_15 : ~halts (TM_from_str "1RB0RA_1LC1LB_1RC1LD_1LE0LB_1RF1RE_---0RG_1RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1RB_1LC1RD_1RE0RB_1LF1LE_---0LG_1LA1LG") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3621_16 : ~halts (TM_from_str "1RB0RA_1LC1RA_1LA0LD_1LE1RF_1LF0LC_1LC1LG_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LA_1RA0RD_1RE1LF_1RF0RC_1RC1RG_---0LC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3621_17 : ~halts (TM_from_str "1RB0RA_1LC1RG_1RB0LD_1LE0LE_1RF0LD_0RB0RE_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LG_1LB0RD_1RE0RE_1LF0RD_0LB0LE_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3621_18 : ~halts (TM_from_str "1RB0RA_1RC0RF_1LD0LC_1RB1RE_0RG1LC_1RG---_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC0LF_1RD0RC_1LB1LE_0LG1RC_1LG---_1LA0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3621_19 : ~halts (TM_from_str "1RB0RA_1RC0RG_0LD1LF_---1LE_0RC0LB_0LG0RE_1RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC0LG_0RD1RF_---1RE_0LC0RB_0RG0LE_1LA0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3621_20 : ~halts (TM_from_str "1RB0RA_1RC0RG_0RD0LA_1RE0LF_1RF1RA_1LD1LC_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC0LG_0LD0RA_1LE0RF_1LF1LA_1RD1RC_0RD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3621_21 : ~halts (TM_from_str "1RB0RA_1RC1LB_1LD1RF_1LA0LE_1LE0LD_0RG1LA_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC1RB_1RD1LF_1RA0RE_1RE0RD_0LG1RA_0RA---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3621_22 : ~halts (TM_from_str "1RB0RA_1RC1LC_1LD1RE_0LF0LA_1RC0RC_0LG0LB_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC1RC_1RD1LE_0RF0RA_1LC0LC_0RG0RB_0RB---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3621_23 : ~halts (TM_from_str "1RB0RA_1RC1RF_1LD1RG_0RC0LE_1LA1LF_1RA0LC_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC1LF_1RD1LG_0LC0RE_1RA1RF_1LA0RC_0RD---") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3621_24 : ~halts (TM_from_str "1RB0RB_0LB1RC_1LD0RA_1LE1LC_1RC0LF_1LG0RD_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0RB1LC_1RD0LA_1RE1RC_1LC0RF_1RG0LD_0RD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
