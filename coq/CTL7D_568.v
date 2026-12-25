(* CTL7D_568.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 568) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_568_00 : ~halts (TM_from_str "1RB0RC_1LC0RA_0RE0LD_0LB1LD_1RC0LF_0LE0LG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LA_0LE0RD_0RB1RD_1LC0RF_0RE0RG_0RE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_568_01 : ~halts (TM_from_str "1RB0RC_1LC0RA_0RE0LD_0LB1LD_1RC0LF_0LE1LG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LA_0LE0RD_0RB1RD_1LC0RF_0RE1RG_0LE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_568_02 : ~halts (TM_from_str "1RB0RC_1LC0RA_0RE0LD_0LB1LD_1RC1RF_0LG---_0LE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LA_0LE0RD_0RB1RD_1LC1LF_0RG---_0RE0RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_568_03 : ~halts (TM_from_str "1RB0RC_1LC0RA_0RE0LD_1LE1LG_1LF0LE_1RB0LB_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LA_0LE0RD_1RE1RG_1RF0RE_1LB0RB_1RE---") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_568_04 : ~halts (TM_from_str "1RB0RC_1LC0RA_0RF0LD_1LE0LG_0LC0LE_1LA1RA_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LA_0LF0RD_1RE0RG_0RC0RE_1RA1LA_1RA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_568_05 : ~halts (TM_from_str "1RB0RC_1LC0RA_0RG0LD_0LE1LF_0RF1LC_1LA---_1LB1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LA_0LG0RD_0RE1RF_0LF1RC_1RA---_1RB1RD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_568_06 : ~halts (TM_from_str "1RB0RC_1LC0RA_1LD0LB_1RE0RG_---0RF_1RD1RA_0LC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LA_1RD0RB_1LE0LG_---0LF_1LD1LA_0RC1RG") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_568_07 : ~halts (TM_from_str "1RB0RC_1LC0RA_1RA0LD_0LC1LE_0RF1LA_0LB0LG_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LA_1LA0RD_0RC1RE_0LF1RA_0RB0RG_1RF---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_568_08 : ~halts (TM_from_str "1RB0RC_1LC0RA_1RB0LD_1LE1LF_1LC1RE_0LG1LD_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LA_1LB0RD_1RE1RF_1RC1LE_0RG1RD_1LD---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_568_09 : ~halts (TM_from_str "1RB0RC_1LC0RA_1RB0LD_1LE1RD_1LF1LG_1LB0LF_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LA_1LB0RD_1RE1LD_1RF1RG_1RB0RF_0RA---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_568_10 : ~halts (TM_from_str "1RB0RC_1LC0RA_1RF0LD_1LE0LG_0RF1LC_---1RG_1RB1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LA_1LF0RD_1RE0RG_0LF1RC_---1LG_1LB1RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_568_11 : ~halts (TM_from_str "1RB0RC_1LC0RA_1RF0RD_1LF1LE_0LC---_0LG0LD_1LA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LA_1LF0LD_1RF1RE_0RC---_0RG0RD_1RA1LD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_568_12 : ~halts (TM_from_str "1RB0RC_1LC0RA_1RG0LD_1RE1LD_0RF1RF_1LA0LC_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LA_1LG0RD_1LE1RD_0LF1LF_1RA0RC_1RF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_568_13 : ~halts (TM_from_str "1RB0RC_1LC0RB_1LE1LD_0LC1LD_1RF1RG_---0RE_1RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LB_1RE1RD_0RC1RD_1LF1LG_---0LE_1LA0RB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_568_14 : ~halts (TM_from_str "1RB0RC_1LC0RB_1LG0RD_0RE1LE_1RF1RA_---0LG_0LC1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LB_1RG0LD_0LE1RE_1LF1LA_---0RG_0RC1RD") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_568_15 : ~halts (TM_from_str "1RB0RC_1LC0RB_1LG0RD_0RF0LE_1LD---_---1RA_0LC1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LB_1RG0LD_0LF0RE_1RD---_---1LA_0RC1RD") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_568_16 : ~halts (TM_from_str "1RB0RC_1LC0RB_1LG0RD_0RF0LE_1LD0LA_---1RA_0LC1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LB_1RG0LD_0LF0RE_1RD0RA_---1LA_0RC1RE") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_568_17 : ~halts (TM_from_str "1RB0RC_1LC0RB_1RD0LC_1RE1RA_0RF0RB_1LB0RG_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LB_1LD0RC_1LE1LA_0LF0LB_1RB0LG_---1RC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_568_18 : ~halts (TM_from_str "1RB0RC_1LC0RC_1LF0LD_1RE1LE_0RA0LG_0LA0LF_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LC_1RF0RD_1LE1RE_0LA0RG_0RA0RF_0RF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_568_19 : ~halts (TM_from_str "1RB0RC_1LC0RC_1RA0LD_0LE1LF_0LB1LC_1LG1RA_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LC_1LA0RD_0RE1RF_0RB1RC_1RG1LA_---1RD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_568_20 : ~halts (TM_from_str "1RB0RC_1LC0RC_1RA0LD_1LE1LB_1LF0LB_1RC1LG_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LC_1LA0RD_1RE1RB_1RF0RB_1LC1RG_1RA---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_568_21 : ~halts (TM_from_str "1RB0RC_1LC0RC_1RD0LC_0RE0RF_0LE1LC_1RA0RG_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LC_1LD0RC_0LE0LF_0RE1RC_1LA0LG_1RE---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_568_22 : ~halts (TM_from_str "1RB0RC_1LC0RC_1RD0LC_1RE0RF_1LF1LD_1RG0LF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LC_1LD0RC_1LE0LF_1RF1RD_1LG0RF_1LA---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_568_23 : ~halts (TM_from_str "1RB0RC_1LC0RC_1RD0LC_1RE0RF_1LF1RA_0RG0LF_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LC_1LD0RC_1LE0LF_1RF1LA_0LG0RF_1RD---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_568_24 : ~halts (TM_from_str "1RB0RC_1LC0RC_1RD0LC_1RE0RF_1LF1RA_1RG0LF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LC_1LD0RC_1LE0LF_1RF1LA_1LG0RF_1LA---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
