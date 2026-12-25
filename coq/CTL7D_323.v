(* CTL7D_323.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 323) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_323_00 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LA0LD_1LA1LC_1RF1LD_0RG1RA_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LE_1RA0RD_1RA1RC_1LF1RD_0LG1LA_---0LA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_323_01 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LA0LD_1RE1LC_1RG0RF_1RG---_1LC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LE_1RA0RD_1LE1RC_1LG0LF_1LG---_1RC1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_323_02 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LA0LD_1RF1LC_1RG0RF_1RG---_1LC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LE_1RA0RD_1LF1RC_1LG0LF_1LG---_1RC1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_323_03 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LA0LE_0LE0LC_1LF0RF_0LC1RG_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LE_1RA0RE_0RE0RC_1RF0LF_0RC1LG_---0LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_323_04 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LA0LG_---1LC_1RF0RE_1LA1RA_1RE1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LE_1RA0RG_---1RC_1LF0LE_1RA1LA_1LE1RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_323_05 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LA1LC_1LA1LB_1RF0RB_---0RG_1RA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LE_1RA1RC_1RA1RB_1LF0LB_---0LG_1LA1RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_323_06 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LA1LC_1LG1LE_1RF1LA_0RB0RE_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LE_1RA1RC_1RG1RE_1LF1RA_0LB0LE_---0RF") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_323_07 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LA1RC_0LF0LC_1RF---_1RG0RA_1RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LE_1RA1LC_0RF0RC_1LF---_1LG0LA_1LA0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_323_08 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LD---_1LA1LE_0RA1LF_0LE1RG_1RE0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LE_1RD---_1RA1RE_0LA1RF_0RE1LG_1LE0LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_323_09 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LD---_1LG0RE_1LD1RF_1RD0RA_1LF1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LE_1RD---_1RG0LE_1RD1LF_1LD0LA_1RF1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_323_10 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LD---_1RC1LA_0RE0RF_1LG1RD_0LG0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LE_1RD---_1LC1RA_0LE0LF_1RG1LD_0RG0RD") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_323_11 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LD0LB_1LA0LA_1LE0RF_---1RG_0LG1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LE_1RD0RB_1RA0RA_1RE0LF_---1LG_0RG1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_323_12 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LD0LB_1LA0LA_1LE0RF_---1RG_1RC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LE_1RD0RB_1RA0RA_1RE0LF_---1LG_1LC1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_323_13 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LD0LE_0RC1LA_0RF0RG_0LG0LC_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LE_1RD0RE_0LC1RA_0LF0LG_0RG0RC_1LA---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_323_14 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LD0LE_1RA1LA_0RG0RF_1RA---_0LD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LE_1RD0RE_1LA1RA_0LG0LF_1LA---_0RD0RC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_323_15 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LD0LE_1RA1LA_0RG0RF_1RA---_0LF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LE_1RD0RE_1LA1RA_0LG0LF_1LA---_0RF0RC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_323_16 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LD0RA_---0LE_1RG0LF_1LB1RC_1RB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LE_1RD0LA_---0RE_1LG0RF_1RB1LC_1LB1RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_323_17 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LD0RA_0LF0LC_1LA0RG_1RD0LA_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LE_1RD0LA_0RF0RC_1RA0LG_1LD0RA_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_323_18 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LD0RB_1LB1LD_1RA0LF_0LG0LE_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LE_1RD0LB_1RB1RD_1LA0RF_0RG0RE_1LC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_323_19 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LD0RG_1LE0LA_1RF0LA_0RA0RE_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LE_1RD0LG_1RE0RA_1LF0RA_0LA0LE_0RE---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_323_20 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LD1LE_1LA0LA_1LE0RF_---1RG_1RC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LE_1RD1RE_1RA0RA_1RE0LF_---1LG_1LC1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_323_21 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LD1RF_1LE0LA_1RF0LA_0RA0RG_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LE_1RD1LF_1RE0RA_1LF0RA_0LA0LG_1LF---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_323_22 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LD1RG_1LE0LA_1RF0LA_0LC0RE_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LE_1RD1LG_1RE0RA_1LF0RA_0RC0LE_0LA---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_323_23 : ~halts (TM_from_str "1RB0LD_1RC1RE_1RD0LG_1LA1LB_1RF1LE_---1RG_0RA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LE_1LD0RG_1RA1RB_1LF1RE_---1LG_0LA0LC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_323_24 : ~halts (TM_from_str "1RB0LD_1RC1RE_1RD1RC_1LA1LE_0RA0LF_1RE0RG_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LE_1LD1LC_1RA1RE_0LA0RF_1LE0LG_1LF---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
