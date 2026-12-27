(* CTL7D_4145.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4145) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4145_00 : ~halts (TM_from_str "1RB1LG_1RC1LF_1RD0RE_0RE---_1LA0RG_1LA1RF_1LB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1RF_1LD0LE_0LE---_1RA0LG_1RA1LF_1RB0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4145_01 : ~halts (TM_from_str "1RB1LG_1RC1RA_1LD0RB_0LF0LE_0RD1RC_1LA---_1RD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1LA_1RD0LB_0RF0RE_0LD1LC_1RA---_1LD0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4145_02 : ~halts (TM_from_str "1RB1LG_1RC1RA_1RD---_0LE1LD_1RF0LF_0RG1LB_1LC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1LA_1LD---_0RE1RD_1LF0RF_0LG1RB_1RC0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4145_03 : ~halts (TM_from_str "1RB1LG_1RC1RB_1RD0LG_1RE0RC_1RF1RB_1LD---_1LA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1LB_1LD0RG_1LE0LC_1LF1LB_1RD---_1RA1RC") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4145_04 : ~halts (TM_from_str "1RB1LG_1RC1RC_1LD0LF_---1LE_1LA0LB_1RA1RF_0LD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1LC_1RD0RF_---1RE_1RA0RB_1LA1LF_0RD0LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4145_05 : ~halts (TM_from_str "1RB1LG_1RC1RD_0LD1LC_1RE0LC_0RF---_0RA1RF_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1LD_0RD1RC_1LE0RC_0LF---_0LA1LF_0LD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4145_06 : ~halts (TM_from_str "1RB1LG_1RC1RD_1LB1RF_---0RE_1LB0RF_1LA0RG_0LE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1LD_1RB1LF_---0LE_1RB0LF_1RA0LG_0RE0RA") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4145_07 : ~halts (TM_from_str "1RB1LG_1RC1RD_1LD1RE_1LE0RB_0RF0LC_---1RA_0LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1LD_1RD1LE_1RE0LB_0LF0RC_---1LA_0RD0LA") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4145_08 : ~halts (TM_from_str "1RB1LG_1RC1RF_1RD0RC_0LE0LA_1LA0LE_1LG---_1LF1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1LF_1LD0LC_0RE0RA_1RA0RE_1RG---_1RF1RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4145_09 : ~halts (TM_from_str "1RB1LG_1RC1RG_1LD1RA_1LE0LD_1LF1LC_1LA---_1RD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1LG_1RD1LA_1RE0RD_1RF1RC_1RA---_1LD0LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4145_10 : ~halts (TM_from_str "1RB1RA_0LC0LB_0RG1RD_1LE---_0RA1LF_1LE0LF_1RC0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RC0RB_0LG1LD_1RE---_0LA1RF_1RE0RF_1LC0LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4145_11 : ~halts (TM_from_str "1RB1RA_0RC0LG_1RD---_1LE0RD_1RF0LD_0LA0RE_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0RG_1LD---_1RE0LD_1LF0RD_0RA0LE_1RA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4145_12 : ~halts (TM_from_str "1RB1RA_0RC1LD_1LD1RG_1LE0LE_1LF0LC_0RA1RD_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC1RD_1RD1LG_1RE0RE_1RF0RC_0LA1LD_0LE---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4145_13 : ~halts (TM_from_str "1RB1RA_0RC1RD_1LD0RF_1LE0LE_1RB1LD_1RG---_0RC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC1LD_1RD0LF_1RE0RE_1LB1RD_1LG---_0LC1RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4145_14 : ~halts (TM_from_str "1RB1RA_1LB1LC_1LD1LF_0LE0LD_1RE0RA_---0LG_0LC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RB1RC_1RD1RF_0RE0RD_1LE0LA_---0RG_0RC0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4145_15 : ~halts (TM_from_str "1RB1RA_1LC0LF_1RD0LB_0RE0RC_0RF1RG_1LB0LE_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0RF_1LD0RB_0LE0LC_0LF1LG_1RB0RE_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4145_16 : ~halts (TM_from_str "1RB1RA_1LC0LG_1RE0LD_0LB0LC_1LA0RF_0RE---_1LA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0RG_1LE0RD_0RB0RC_1RA0LF_0LE---_1RA0LC") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4145_17 : ~halts (TM_from_str "1RB1RA_1LC0RC_1LF0RD_0RB1RE_1RD0LE_1LG0LE_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LC_1RF0LD_0LB1LE_1LD0RE_1RG0RE_1LA---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4145_18 : ~halts (TM_from_str "1RB1RA_1LC0RE_---0LD_1RE0LF_1LA0RC_0LD1LG_0LF1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LE_---0RD_1LE0RF_1RA0LC_0RD1RG_0RF1RF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4145_19 : ~halts (TM_from_str "1RB1RA_1LC0RE_---1LD_0RD1LE_0RA1LF_0LE1LG_0LB1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LE_---1RD_0LD1RE_0LA1RF_0RE1RG_0RB1RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4145_20 : ~halts (TM_from_str "1RB1RA_1LC0RE_1RD0LD_1LA0LC_1RF1RG_0LE1RB_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LE_1LD0RD_1RA0RC_1LF1LG_0RE1LB_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4145_21 : ~halts (TM_from_str "1RB1RA_1LC0RE_1RD0LD_1RA0LC_1RF0RG_1LA1RB_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LE_1LD0RD_1LA0RC_1LF0LG_1RA1LB_0RE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4145_22 : ~halts (TM_from_str "1RB1RA_1LC0RE_1RD0LD_1RA0LC_1RF0RG_1RA0LA_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LE_1LD0RD_1LA0RC_1LF0LG_1LA0RA_1RD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4145_23 : ~halts (TM_from_str "1RB1RA_1LC0RE_1RF0LD_1LA0LC_1RF0RG_1LA1RB_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LE_1LF0RD_1RA0RC_1LF0LG_1RA1LB_0RD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4145_24 : ~halts (TM_from_str "1RB1RA_1LC0RF_---0LD_0RE0LG_1LF1LE_1RA0LE_1RB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LF_---0RD_0LE0RG_1RF1RE_1LA0RE_1LB0RB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
