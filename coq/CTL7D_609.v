(* CTL7D_609.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 609) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_609_00 : ~halts (TM_from_str "1RB0LE_1RC0RC_1RD1LA_1LE1RD_1LF1LC_1LA1LG_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LC_1LD1RA_1RE1LD_1RF1RC_1RA1RG_---1RF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_609_01 : ~halts (TM_from_str "1RB0LE_1RC0RD_0RD---_1RE0RG_1RF0LA_0LG1LF_1RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LD_0LD---_1LE0LG_1LF0RA_0RG1RF_1LA1RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_609_02 : ~halts (TM_from_str "1RB0LE_1RC0RD_1LC0LB_1RE1LD_1RG1LF_---0LA_1LD1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LD_1RC0RB_1LE1RD_1LG1RF_---0RA_1RD1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_609_03 : ~halts (TM_from_str "1RB0LE_1RC0RD_1RD---_1LE0RA_0LG0LF_0RA1LF_0RC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LD_1LD---_1RE0LA_0RG0RF_0LA1RF_0LC0RA") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_609_04 : ~halts (TM_from_str "1RB0LE_1RC0RF_1LD---_1LA1RD_0RC0LA_1LF0RG_1RA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LF_1RD---_1RA1LD_0LC0RA_1RF0LG_1LA1RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_609_05 : ~halts (TM_from_str "1RB0LE_1RC0RF_1LD1RE_1RF1LE_1RA0LD_1RG---_0RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LF_1RD1LE_1LF1RE_1LA0RD_1LG---_0LE0RE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_609_06 : ~halts (TM_from_str "1RB0LE_1RC0RF_1RD1LB_1LA1RG_1LA0LA_1RB0RC_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LF_1LD1RB_1RA1LG_1RA0RA_1LB0LC_1LF---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_609_07 : ~halts (TM_from_str "1RB0LE_1RC1LA_0RD0RF_1LE0RE_1LB0LB_0LB0RG_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1RA_0LD0LF_1RE0LE_1RB0RB_0RB0LG_---1RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_609_08 : ~halts (TM_from_str "1RB0LE_1RC1LC_1LD0RA_1RF0LE_0LD0LB_1RG0LC_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1RC_1RD0LA_1LF0RE_0RD0RB_1LG0RC_1LF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_609_09 : ~halts (TM_from_str "1RB0LE_1RC1RD_1LD---_1LE0RB_1LF1LD_1RF0LG_0RE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LD_1RD---_1RE0LB_1RF1RD_1LF0RG_0LE0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_609_10 : ~halts (TM_from_str "1RB0LE_1RC1RD_1LD0RD_1LE0RB_0LF1LD_0LA1LG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LD_1RD0LD_1RE0LB_0RF1RD_0RA1RG_0LC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_609_11 : ~halts (TM_from_str "1RB0LE_1RC1RD_1RD1RC_1LA0RF_1LC0LA_1RB1RG_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LD_1LD1LC_1RA0LF_1RC0RA_1LB1LG_1LC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_609_12 : ~halts (TM_from_str "1RB0LE_1RC1RF_1LD---_---1LA_1LA0LA_1LF0RG_0LG1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LF_1RD---_---1RA_1RA0RA_1RF0LG_0RG1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_609_13 : ~halts (TM_from_str "1RB0LE_1RC1RF_1LD---_0LE1LD_1RF0LG_0RA0RD_1RE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LF_1RD---_0RE1RD_1LF0RG_0LA0LD_1LE0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_609_14 : ~halts (TM_from_str "1RB0LE_1RC1RG_0RD1RA_1LE1RC_1LC0LF_1LE0LB_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LG_0LD1LA_1RE1LC_1RC0RF_1RE0RB_0RD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_609_15 : ~halts (TM_from_str "1RB0LE_1RC1RG_1RD1LE_1LA---_1LA1LF_1LA0LC_1RA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LG_1LD1RE_1RA---_1RA1RF_1RA0RC_1LA0LA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_609_16 : ~halts (TM_from_str "1RB0LE_1RC1RG_1RD1RE_1LA0RF_0RB0LA_1LG1RD_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LG_1LD1LE_1RA0LF_0LB0RA_1RG1LD_0RE---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_609_17 : ~halts (TM_from_str "1RB0LF_0LB1LC_0LD1LC_1RE0LE_1RA1LG_0RA0RD_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RB1RC_0RD1RC_1LE0RE_1LA1RG_0LA0LD_---0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_609_18 : ~halts (TM_from_str "1RB0LF_0LC0RB_1RD1LA_0RE0LF_1LF0RA_1LG---_0LC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0LB_1LD1RA_0LE0RF_1RF0LA_1RG---_0RC0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_609_19 : ~halts (TM_from_str "1RB0LF_0LC1RC_0RA1RD_0RE---_1LE1RF_1RG0LA_1RB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC1LC_0LA1LD_0LE---_1RE1LF_1LG0RA_1LB1LA") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_609_20 : ~halts (TM_from_str "1RB0LF_0LC1RD_1LA0RB_1RE0LG_0RB1RE_---0RG_1LB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC1LD_1RA0LB_1LE0RG_0LB1LE_---0LG_1RB1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_609_21 : ~halts (TM_from_str "1RB0LF_0LC1RD_1RD1LA_0RE1RB_1LE0RA_1LB0LG_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC1LD_1LD1RA_0LE1LB_1RE0LA_1RB0RG_1LE---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_609_22 : ~halts (TM_from_str "1RB0LF_0LC1RG_0LE0RD_1RE---_1LA0RB_1LC1LF_0RE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC1LG_0RE0LD_1LE---_1RA0LB_1RC1RF_0LE1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_609_23 : ~halts (TM_from_str "1RB0LF_0RC---_0RD0RF_1LD0LE_0LA1RF_1RA0RG_0RC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC---_0LD0LF_1RD0RE_0RA1LF_1LA0LG_0LC0RD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_609_24 : ~halts (TM_from_str "1RB0LF_0RC0LA_1RD1RG_1RE0LA_1LF1RC_1RA1LA_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0RA_1LD1LG_1LE0RA_1RF1LC_1LA1RA_0RD---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
