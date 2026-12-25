(* CTL7D_307.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 307) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_307_00 : ~halts (TM_from_str "1RB0LA_1RC0LF_0RD0RA_1LE1RF_1LB---_0RE0LG_0LB1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0RF_0LD0LA_1RE1LF_1RB---_0LE0RG_0RB1RB") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_307_01 : ~halts (TM_from_str "1RB0LA_1RC0LG_1LD1RB_1LG1LE_0RA1LF_1LE0LD_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0RG_1RD1LB_1RG1RE_0LA1RF_1RE0RD_---1LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_307_02 : ~halts (TM_from_str "1RB0LA_1RC0RD_1LD0RE_1RF1LA_---1RA_0RG1RA_1RB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LD_1RD0LE_1LF1RA_---1LA_0LG1LA_1LB0RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_307_03 : ~halts (TM_from_str "1RB0LA_1RC0RF_1LD---_0LF1LE_1RA1LD_1RG0RE_0RB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LF_1RD---_0RF1RE_1LA1RD_1LG0LE_0LB1LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_307_04 : ~halts (TM_from_str "1RB0LA_1RC0RG_0RD0RF_1LE0LD_1LF1LA_0RA0LE_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LG_0LD0LF_1RE0RD_1RF1RA_0LA0RE_1RF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_307_05 : ~halts (TM_from_str "1RB0LA_1RC0RG_0RD1LC_0RE0LD_1LF1RA_0LG---_1LD1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LG_0LD1RC_0LE0RD_1RF1LA_0RG---_1RD1RE") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_307_06 : ~halts (TM_from_str "1RB0LA_1RC0RG_1RD1LD_0LE0RF_1RA1LE_1RE1LC_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LG_1LD1RD_0RE0LF_1LA1RE_1LE1RC_---1LE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_307_07 : ~halts (TM_from_str "1RB0LA_1RC0RG_1RD1LF_0LE1LC_1RA1LE_1LB1RF_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LG_1LD1RF_0RE1RC_1LA1RE_1RB1LF_---1LE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_307_08 : ~halts (TM_from_str "1RB0LA_1RC1LE_0RD0RC_1LA0LG_0LF1LE_0LA---_1LG1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1RE_0LD0LC_1RA0RG_0RF1RE_0RA---_1RG1RA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_307_09 : ~halts (TM_from_str "1RB0LA_1RC1LG_0RD0RE_0LE0RF_1LA1RB_0RB1LE_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1RG_0LD0LE_0RE0LF_1RA1LB_0LB1RE_---0RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_307_10 : ~halts (TM_from_str "1RB0LA_1RC1RE_1LD0RB_---1LA_1RF1RG_1LG0RC_1RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LE_1RD0LB_---1RA_1LF1LG_1RG0LC_1LA0RC") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_307_11 : ~halts (TM_from_str "1RB0LA_1RC1RG_1RD0RF_0LE0RF_1RA1LE_1RE1LC_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LG_1LD0LF_0RE0LF_1LA1RE_1LE1RC_---0RF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_307_12 : ~halts (TM_from_str "1RB0LB_0LC0RE_---1LD_0LE0LA_1RF1LE_0RG0RA_1LG1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC0LE_---1RD_0RE0RA_1LF1RE_0LG0LA_1RG1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_307_13 : ~halts (TM_from_str "1RB0LB_0LC0RE_1LF1LD_0LE1LB_1RA0LC_1RE0LG_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC0LE_1RF1RD_0RE1RB_1LA0RC_1LE0RG_---1RC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_307_14 : ~halts (TM_from_str "1RB0LB_0LC0RF_0RA1LD_1LE1LA_0LC0RC_1RG1RC_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC0LF_0LA1RD_1RE1RA_0RC0LC_1LG1LC_---1RA") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_307_15 : ~halts (TM_from_str "1RB0LB_0LC0RG_1LD1LB_1LE---_0LF1LF_0RA1LE_0RF1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC0LG_1RD1RB_1RE---_0RF1RF_0LA1RE_0LF1RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_307_16 : ~halts (TM_from_str "1RB0LB_0LC1LA_---1LD_0LE0LA_0RF0LG_1RG1RB_1RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC1RA_---1RD_0RE0RA_0LF0RG_1LG1LB_1LA1LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_307_17 : ~halts (TM_from_str "1RB0LB_0LC1LA_0RD0LB_1RE0LD_1RF---_1RG1RC_1LC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC1RA_0LD0RB_1LE0RD_1LF---_1LG1LC_1RC0LE") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_307_18 : ~halts (TM_from_str "1RB0LB_0LC1LC_1LA1RD_0LB0RE_0RG1RF_1LB0RA_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC1RC_1RA1LD_0RB0LE_0LG1LF_1RB0LA_1LD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_307_19 : ~halts (TM_from_str "1RB0LB_0LC1LC_1LD1LB_0RE0LA_0RG1RF_0RD1RE_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC1RC_1RD1RB_0LE0RA_0LG1LF_0LD1LE_1RF---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_307_20 : ~halts (TM_from_str "1RB0LB_0LC1LE_0RF0LD_1LA1RC_1LG1LC_1LC1RF_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC1RE_0LF0RD_1RA1LC_1RG1RC_1RC1LF_---1LB") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_307_21 : ~halts (TM_from_str "1RB0LB_0LC1LF_1RA1LD_0RE0LA_1LE1RC_0RE1RG_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC1RF_1LA1RD_0LE0RA_1RE1LC_0LE1LG_---0LF") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_307_22 : ~halts (TM_from_str "1RB0LB_0LC1RD_0RE0LD_1LA0LG_1RF1LF_1RG---_0RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC1LD_0LE0RD_1RA0RG_1LF1RF_1LG---_0LA0LE") (RWL_mod_FAR 20000 10000 2 3200 2 3 3 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_307_23 : ~halts (TM_from_str "1RB0LB_0LC1RF_---1LD_1RE0LA_1LC0RF_1RE1RG_1RF1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC1LF_---1RD_1LE0RA_1RC0LF_1LE1LG_1LF1RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_307_24 : ~halts (TM_from_str "1RB0LB_0LC1RF_0RE1LD_0LE0LA_1RA0LG_1LB0RF_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC1LF_0LE1RD_0RE0RA_1LA0RG_1RB0LF_0LD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
