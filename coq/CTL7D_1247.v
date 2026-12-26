(* CTL7D_1247.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1247) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1247_00 : ~halts (TM_from_str "1RB1LF_1RC1LD_1LD1RE_1LA1LB_0RC1RE_0LD0LG_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1RD_1RD1LE_1RA1RB_0LC1LE_0RD0RG_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1247_01 : ~halts (TM_from_str "1RB1LF_1RC1LD_1RD---_1RE0RB_1LA0RG_1LG0LF_0LB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1RD_1LD---_1LE0LB_1RA0LG_1RG0RF_0RB1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1247_02 : ~halts (TM_from_str "1RB1LF_1RC1LE_0RD0LD_1LA0RG_1RD0LA_0RE0RC_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1RE_0LD0RD_1RA0LG_1LD0RA_0LE0LC_1LE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1247_03 : ~halts (TM_from_str "1RB1LF_1RC1LE_0RD0RG_1RE---_1LA1RE_1LB0LA_1LD0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1RE_0LD0LG_1LE---_1RA1LE_1RB0RA_1RD0LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1247_04 : ~halts (TM_from_str "1RB1LF_1RC1LE_0RD0RG_1RE---_1LA1RE_1LB0LA_1LF0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1RE_0LD0LG_1LE---_1RA1LE_1RB0RA_1RF0LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1247_05 : ~halts (TM_from_str "1RB1LF_1RC1LE_1LD0RD_1LD1RB_---0LA_0LG0LE_1RC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1RE_1RD0LD_1RD1LB_---0RA_0RG0RE_1LC1RA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1247_06 : ~halts (TM_from_str "1RB1LF_1RC1LE_1LD0RG_1LB1RD_1LB0LA_1LB0LB_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1RE_1RD0LG_1RB1LD_1RB0RA_1RB0RB_---1LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1247_07 : ~halts (TM_from_str "1RB1LF_1RC1LE_1LD1RG_---1LB_1RA0LD_1LB0LA_1LA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1RE_1RD1LG_---1RB_1LA0RD_1RB0RA_1RA0LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1247_08 : ~halts (TM_from_str "1RB1LF_1RC1LE_1RD0LA_1LE0RD_0RC0LB_1LG0LC_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1RE_1LD0RA_1RE0LD_0LC0RB_1RG0RC_0LE---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1247_09 : ~halts (TM_from_str "1RB1LF_1RC1LE_1RD0LF_1RE---_0LA1RG_1LA0LA_1RG0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1RE_1LD0RF_1LE---_0RA1LG_1RA0RA_1LG0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1247_10 : ~halts (TM_from_str "1RB1LF_1RC1LE_1RD0RG_0RE---_1LA1RE_1LB0LA_1LA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1RE_1LD0LG_0LE---_1RA1LE_1RB0RA_1RA0LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1247_11 : ~halts (TM_from_str "1RB1LF_1RC1LF_1LD1RE_0LA1LD_0RG1LF_0LB0RD_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1RF_1RD1LE_0RA1RD_0LG1RF_0RB0LD_---0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1247_12 : ~halts (TM_from_str "1RB1LF_1RC1LF_1LD1RG_1RE0LD_1LF0RC_0LC0LF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1RF_1RD1LG_1LE0RD_1RF0LC_0RC0RF_1LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1247_13 : ~halts (TM_from_str "1RB1LF_1RC1LG_0RD0LF_1RE1RB_1LC---_1LB1LA_1LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1RG_0LD0RF_1LE1LB_1RC---_1RB1RA_1RA0RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1247_14 : ~halts (TM_from_str "1RB1LF_1RC1LG_0RD0RE_1LB---_1LF0RF_1LB0LA_1LA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1RG_0LD0LE_1RB---_1RF0LF_1RB0RA_1RA1LG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1247_15 : ~halts (TM_from_str "1RB1LF_1RC1LG_0RD0RE_1RE---_1LA0RF_1LB0LA_1LA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1RG_0LD0LE_1LE---_1RA0LF_1RB0RA_1RA1LG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1247_16 : ~halts (TM_from_str "1RB1LF_1RC1LG_1RD0LE_0LE0RC_1LC0LA_1RC0LB_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1RG_1LD0RE_0RE0LC_1RC0RA_1LC0RB_---1RC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1247_17 : ~halts (TM_from_str "1RB1LF_1RC1LG_1RD0RE_0LE---_1LA0RF_1LB0LA_1LA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1RG_1LD0LE_0RE---_1RA0LF_1RB0RA_1RA1LG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1247_18 : ~halts (TM_from_str "1RB1LF_1RC1LG_1RD1RB_0LE1LD_1LB0LA_---0RD_1LA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1RG_1LD1LB_0RE1RD_1RB0RA_---0LD_1RA0LF") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1247_19 : ~halts (TM_from_str "1RB1LF_1RC1RA_0RD0LF_1LE0RE_0LF0RA_0LG0LA_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LA_0LD0RF_1RE0LE_0RF0LA_0RG0RA_1LA---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1247_20 : ~halts (TM_from_str "1RB1LF_1RC1RA_0RD0RG_1LE---_1LA1LB_0LA0RG_0RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LA_0LD0LG_1RE---_1RA1RB_0RA0LG_0LE0RE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1247_21 : ~halts (TM_from_str "1RB1LF_1RC1RA_1LD0RB_0LE0RD_1LF---_0LG0LC_1LA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LA_1RD0LB_0RE0LD_1RF---_0RG0RC_1RA0LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1247_22 : ~halts (TM_from_str "1RB1LF_1RC1RA_1LD0RB_0LG0LE_1LA1RC_1RD0LC_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LA_1RD0LB_0RG0RE_1RA1LC_1LD0RC_1RF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1247_23 : ~halts (TM_from_str "1RB1LF_1RC1RA_1LD0RB_1LG0LE_1LA1RC_0LE0LC_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LA_1RD0LB_1RG0RE_1RA1LC_0RE0RC_0LD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1247_24 : ~halts (TM_from_str "1RB1LF_1RC1RA_1LD0RB_1LG0LE_1LA1RC_0LE0LC_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LA_1RD0LB_1RG0RE_1RA1LC_0RE0RC_1RB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
