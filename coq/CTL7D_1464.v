(* CTL7D_1464.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1464) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1464_00 : ~halts (TM_from_str "1RB1LC_1LC1RG_1LE0RD_---0RC_0LF0RA_1RG0LG_0RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1LG_1RE0LD_---0LC_0RF0LA_1LG0RG_0LB0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1464_01 : ~halts (TM_from_str "1RB1LC_1RC---_1RD1LE_1LA1RE_0RF0LA_0RC1RG_0RA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC---_1LD1RE_1RA1LE_0LF0RA_0LC1LG_0LA1LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1464_02 : ~halts (TM_from_str "1RB1LC_1RC0LF_1RD0RA_1RE0RC_0LB---_1LG1LF_1LB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0RF_1LD0LA_1LE0LC_0RB---_1RG1RF_1RB1LG") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1464_03 : ~halts (TM_from_str "1RB1LC_1RC0LG_1RD0RA_0RE0RC_1RF---_1LB1RF_1LF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0RG_1LD0LA_0LE0LC_1LF---_1RB1LF_1RF1RG") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1464_04 : ~halts (TM_from_str "1RB1LC_1RC0RG_1LA0RD_1LF0LE_0LD0LD_1RF0RA_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0LG_1RA0LD_1RF0RE_0RD0RD_1LF0LA_---0LF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1464_05 : ~halts (TM_from_str "1RB1LC_1RC1LB_0RD0LF_1RE---_1RF1RA_0RG0LB_1LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1RB_0LD0RF_1LE---_1LF1LA_0LG0RB_1RA0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1464_06 : ~halts (TM_from_str "1RB1LC_1RC1RE_0LD1LA_1RG0LC_0RF0RG_0RB---_1LC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1LE_0RD1RA_1LG0RC_0LF0LG_0LB---_1RC1LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1464_07 : ~halts (TM_from_str "1RB1LC_1RC1RE_1LA0LD_1LA1LA_0RF1RG_1RD0RC_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1LE_1RA0RD_1RA1RA_0LF1LG_1LD0LC_---1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1464_08 : ~halts (TM_from_str "1RB1LC_1RC1RE_1LD---_0LE0RB_0LA1LF_0LB1RG_1LF0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1LE_1RD---_0RE0LB_0RA1RF_0RB1LG_1RF0LG") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1464_09 : ~halts (TM_from_str "1RB1LC_1RC1RE_1LD0LD_1LE1LA_0RF1RG_1LB1RB_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1LE_1RD0RD_1RE1RA_0LF1LG_1RB1LB_---0LF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1464_10 : ~halts (TM_from_str "1RB1LC_1RC1RF_0LD1LG_1LA1LE_1LD0RD_0RE0LE_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1LF_0RD1RG_1RA1RE_1RD0LD_0LE0RE_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1464_11 : ~halts (TM_from_str "1RB1LD_0LC1RG_1RA1LC_---1LE_0LF0LA_0RA1LE_1LF0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC1LG_1LA1RC_---1RE_0RF0RA_0LA1RE_1RF0LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1464_12 : ~halts (TM_from_str "1RB1LD_0RC0LA_1LA1RF_1LE1RE_0LA1LE_---0RG_1RC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0RA_1RA1LF_1RE1LE_0RA1RE_---0LG_1LC1LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1464_13 : ~halts (TM_from_str "1RB1LD_0RC0LE_1RD---_1LE0LB_1RF0LD_1LA0RG_0RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0RE_1LD---_1RE0RB_1LF0RD_1RA0LG_0LA1LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1464_14 : ~halts (TM_from_str "1RB1LD_0RC0LF_1RD1LC_1LE0RC_1LB0RA_1LE0LG_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0RF_1LD1RC_1RE0LC_1RB0LA_1RE0RG_---1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1464_15 : ~halts (TM_from_str "1RB1LD_0RC1LA_1LA0RF_0LE1LA_1LF1LD_0LA1RG_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1RA_1RA0LF_0RE1RA_1RF1RD_0RA1LG_---1LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1464_16 : ~halts (TM_from_str "1RB1LD_1LC0LB_0RA0LB_1RE0RD_1RC0RF_1RD0RG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0RB_0LA0RB_1LE0LD_1LC0LF_1LD0LG_0RE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1464_17 : ~halts (TM_from_str "1RB1LD_1LC0LE_1RE0LD_1RA0LA_1RB0RF_1RC1RG_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0RE_1LE0RD_1LA0RA_1LB0LF_1LC1LG_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1464_18 : ~halts (TM_from_str "1RB1LD_1LC0LG_---0LD_1RE0RG_1RF1LB_1LA0LD_1RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0RG_---0RD_1LE0LG_1LF1RB_1RA0RD_1LE0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1464_19 : ~halts (TM_from_str "1RB1LD_1LC0RA_---0RD_0RF0LE_1LF0LD_1LG1RA_1RF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LA_---0LD_0LF0RE_1RF0RD_1RG1LA_1LF0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1464_20 : ~halts (TM_from_str "1RB1LD_1LC0RC_1RB1RA_1RE1LA_1RB1LF_---0LG_1RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LC_1LB1LA_1LE1RA_1LB1RF_---0RG_1LE0RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1464_21 : ~halts (TM_from_str "1RB1LD_1LC0RE_1LD0LB_1RB1LF_0LD0RA_1LG---_1RB1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LE_1RD0RB_1LB1RF_0RD0LA_1RG---_1LB1RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1464_22 : ~halts (TM_from_str "1RB1LD_1LC0RG_0LD0LC_1RD1LE_1LC1RF_1RA0RE_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LG_0RD0RC_1LD1RE_1RC1LF_1LA0LE_---1RD") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1464_23 : ~halts (TM_from_str "1RB1LD_1LC0RG_1LG0RA_1RE0LE_0RB0LF_---0RC_0LD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LG_1RG0LA_1LE0RE_0LB0RF_---0LC_0RD1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1464_24 : ~halts (TM_from_str "1RB1LD_1LC1LD_0LD0LC_0LE0RG_1RE0RF_1LA---_0LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1RD_0RD0RC_0RE0LG_1LE0LF_1RA---_0RG1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
