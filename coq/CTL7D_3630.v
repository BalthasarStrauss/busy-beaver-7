(* CTL7D_3630.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3630) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3630_00 : ~halts (TM_from_str "1RB0RG_1LC1RD_1LA1LC_1RA0RE_1RF1LA_0LB1LG_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LD_1RA1RC_1LA0LE_1LF1RA_0RB1RG_---0RC") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3630_01 : ~halts (TM_from_str "1RB0RG_1LC1RD_1RD1RC_1LE0RA_1RF0LF_1LC0LE_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LD_1LD1LC_1RE0LA_1LF0RF_1RC0RE_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3630_02 : ~halts (TM_from_str "1RB0RG_1LC1RG_1LD0LC_0LE0LG_1RE1RF_0LA---_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LG_1RD0RC_0RE0RG_1LE1LF_0RA---_1LA0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3630_03 : ~halts (TM_from_str "1RB0RG_1RC---_1LD0RE_1LF0LC_1LC1RA_1RA1LD_1RA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC---_1RD0LE_1RF0RC_1RC1LA_1LA1RD_1LA1RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3630_04 : ~halts (TM_from_str "1RB0RG_1RC---_1LD0RG_1RG1RE_1RF0LF_0RC1LA_0LE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC---_1RD0LG_1LG1LE_1LF0RF_0LC1RA_0RE1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3630_05 : ~halts (TM_from_str "1RB0RG_1RC0RA_1RD1RC_1LE0RD_1RB0LF_1LE0LE_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LA_1LD1LC_1RE0LD_1LB0RF_1RE0RE_0RE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3630_06 : ~halts (TM_from_str "1RB0RG_1RC0RB_1RD0RF_1LE0LD_0LF0LD_0RA0LA_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LB_1LD0LF_1RE0RD_0RF0RD_0LA0RA_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3630_07 : ~halts (TM_from_str "1RB0RG_1RC0RC_1RD0LC_1LE1RF_1LC1LC_---1RG_1LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LC_1LD0RC_1RE1LF_1RC1RC_---1LG_1RD0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3630_08 : ~halts (TM_from_str "1RB0RG_1RC0RC_1RD0RD_0LE0RE_1RA1LF_1LD0LF_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LC_1LD0LD_0RE0LE_1LA1RF_1RD0RF_---0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3630_09 : ~halts (TM_from_str "1RB0RG_1RC0RD_1RD0LA_1LE1LF_1LB0LF_0RF0LD_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LD_1LD0RA_1RE1RF_1RB0RF_0LF0RD_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3630_10 : ~halts (TM_from_str "1RB0RG_1RC0RE_1RD1RA_1LE1RF_1LG0LD_1LB---_1RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LE_1LD1LA_1RE1LF_1RG0RD_1RB---_1LA0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3630_11 : ~halts (TM_from_str "1RB0RG_1RC0RF_1LD0RG_1LE0LE_1RB0LD_1RB1RA_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LF_1RD0LG_1RE0RE_1LB0RD_1LB1LA_0LD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3630_12 : ~halts (TM_from_str "1RB0RG_1RC1RA_1RD0RC_1RE1LC_0LF---_1LG1LF_1RB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LA_1LD0LC_1LE1RC_0RF---_1RG1RF_1LB0RF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3630_13 : ~halts (TM_from_str "1RB0RG_1RC1RB_1LD0RF_1RA0LE_1LD0LD_1LC0RD_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LB_1RD0LF_1LA0RE_1RD0RD_1RC0LD_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3630_14 : ~halts (TM_from_str "1RB1LA_0LC0RA_0LD1LC_1RE0LE_0RF0LC_1LB1RG_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RC0LA_0RD1RC_1LE0RE_0LF0RC_1RB1LG_0LB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3630_15 : ~halts (TM_from_str "1RB1LA_0LC0RD_0RB1LC_1LE1RD_1LF0LA_1LA1LG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RC0LD_0LB1RC_1RE1LD_1RF0RA_1RA1RG_---0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3630_16 : ~halts (TM_from_str "1RB1LA_0LC1LC_---1LD_1RE0LG_1LA0RF_1RE1RB_1LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RC1RC_---1RD_1LE0RG_1RA0LF_1LE1LB_1RA0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3630_17 : ~halts (TM_from_str "1RB1LA_0LC1LD_1LA0LC_1LC1RE_0RD1LF_---0LG_1RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RC1RD_1RA0RC_1RC1LE_0LD1RF_---0RG_1LE0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3630_18 : ~halts (TM_from_str "1RB1LA_0LC1LG_1RD1LD_1RE1RF_0LC0RC_---0LA_0LB1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RC1RG_1LD1RD_1LE1LF_0RC0LC_---0RA_0RB1RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3630_19 : ~halts (TM_from_str "1RB1LA_0RC0LE_1RD0LA_1LE1RG_1LF1LE_0RC1LA_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0RE_1LD0RA_1RE1LG_1RF1RE_0LC1RA_---1LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3630_20 : ~halts (TM_from_str "1RB1LA_0RC0LE_1RD0LA_1RE1RF_0LA1LE_1RG1RC_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0RE_1LD0RA_1LE1LF_0RA1RE_1LG1LC_0LE---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3630_21 : ~halts (TM_from_str "1RB1LA_0RC0LF_0RD0RB_1LD1LE_0LA1RE_1LG1LC_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0RF_0LD0LB_1RD1RE_0RA1LE_1RG1RC_0LF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3630_22 : ~halts (TM_from_str "1RB1LA_0RC0LF_1RD0RF_0RE1RG_1LF---_0LA1LF_1RB1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0RF_1LD0LF_0LE1LG_1RF---_0RA1RF_1LB1LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3630_23 : ~halts (TM_from_str "1RB1LA_0RC1LE_0LD0RD_1LE1RF_1LD0LA_0RG1RD_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1RE_0RD0LD_1RE1LF_1RD0RA_0LG1LD_---0LE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3630_24 : ~halts (TM_from_str "1RB1LA_0RC1LF_0RD0RB_1LD1LE_0LA0LG_0RA0RE_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1RF_0LD0LB_1RD1RE_0RA0RG_0LA0LE_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
