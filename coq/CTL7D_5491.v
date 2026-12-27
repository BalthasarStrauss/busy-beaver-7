(* CTL7D_5491.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5491) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5491_00 : ~halts (TM_from_str "1RB0RG_1RC---_1LD0LA_0LD1RE_0RC0RF_1LF0RA_0LB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC---_1RD0RA_0RD1LE_0LC0LF_1RF0LA_0RB0LE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5491_01 : ~halts (TM_from_str "1RB0RG_1RC---_1LD1LF_1LB1LE_1LC0LE_1RC0RA_0RE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC---_1RD1RF_1RB1RE_1RC0RE_1LC0LA_0LE1LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5491_02 : ~halts (TM_from_str "1RB0RG_1RC1RD_1LD0RB_0RA0RE_0LC1LF_0LE0RE_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LD_1RD0LB_0LA0LE_0RC1RF_0RE0LE_0LB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5491_03 : ~halts (TM_from_str "1RB1LA_1LC0RB_0LE0LD_0LC1LF_0RE1RA_0LG0RE_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LB_0RE0RD_0RC1RF_0LE1LA_0RG0LE_1RC---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5491_04 : ~halts (TM_from_str "1RB1LA_1LC1RE_0RE1LD_1RA0LF_---0RD_1LG0LG_0RC1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC1LE_0LE1RD_1LA0RF_---0LD_1RG0RG_0LC1RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5491_05 : ~halts (TM_from_str "1RB1LA_1LC1RG_1LD1RC_---0LE_0LF1LE_0RF0LG_0RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC1LG_1RD1LC_---0RE_0RF1RE_0LF0RG_0LA0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5491_06 : ~halts (TM_from_str "1RB1LA_1RC0RE_1LD1RG_0RB0LA_1RF0LG_---0RD_1RC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LE_1RD1LG_0LB0RA_1LF0RG_---0LD_1LC0RA") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5491_07 : ~halts (TM_from_str "1RB1LB_0LC1RE_0LB0RD_1LA---_1LB0RF_1RD0RG_1LG0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RC1LE_0RB0LD_1RA---_1RB0LF_1LD0LG_1RG0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5491_08 : ~halts (TM_from_str "1RB1LB_0RC0LD_1LA1RC_0LG1LE_0LF1LA_1RB0RB_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0RD_1RA1LC_0RG1RE_0RF1RA_1LB0LB_1LE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5491_09 : ~halts (TM_from_str "1RB1LB_0RC0LG_0RD0LE_1LE1RD_1LC0LF_0LA0RD_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0RG_0LD0RE_1RE1LD_1RC0RF_0RA0LD_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5491_10 : ~halts (TM_from_str "1RB1LB_0RC0RE_1LD0RF_0LD1RA_1LE0RA_1RG0RB_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0LE_1RD0LF_0RD1LA_1RE0LA_1LG0LB_1RC---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5491_11 : ~halts (TM_from_str "1RB1LB_0RC0RF_1RD1LE_1LA---_0LE1RA_0RB0RG_1LG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0LF_1LD1RE_1RA---_0RE1LA_0LB0LG_1RG0LB") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5491_12 : ~halts (TM_from_str "1RB1LB_0RC1LD_1LB1RC_1LE0LF_---0RD_0LG1LA_1RB0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC1RD_1RB1LC_1RE0RF_---0LD_0RG1RA_1LB0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5491_13 : ~halts (TM_from_str "1RB1LB_0RC1LD_1RD0RG_0LE0LA_1RG1LF_0LG---_1LA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC1RD_1LD0LG_0RE0RA_1LG1RF_0RG---_1RA1LG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5491_14 : ~halts (TM_from_str "1RB1LB_1LC0LB_0RF1RD_---1RE_1LA0RA_---0RG_1RE1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0RB_0LF1LD_---1LE_1RA0LA_---0LG_1LE1LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5491_15 : ~halts (TM_from_str "1RB1LB_1LC0LF_1LD0RC_1RE0LA_0RC1RC_0LG0LD_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0RF_1RD0LC_1LE0RA_0LC1LC_0RG0RD_1LE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5491_16 : ~halts (TM_from_str "1RB1LB_1RC0LF_1RD0RG_1LE1RC_0LB0LA_1LD0LE_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0RF_1LD0LG_1RE1LC_0RB0RA_1RD0RE_0LD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5491_17 : ~halts (TM_from_str "1RB1LB_1RC0RB_1LD1RB_1LB0LE_1LF0LD_1LA0LG_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0LB_1RD1LB_1RB0RE_1RF0RD_1RA0RG_---1LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5491_18 : ~halts (TM_from_str "1RB1LC_0LC1LA_1RC1LD_1LE1RF_0LB1LG_1LD0RF_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RC1RA_1LC1RD_1RE1LF_0RB1RG_1RD0LF_---0RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5491_19 : ~halts (TM_from_str "1RB1LC_0RC1LF_1RD0LB_1RE1RC_1LA0RG_0LA0LF_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC1RF_1LD0RB_1LE1LC_1RA0LG_0RA0RF_0LC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5491_20 : ~halts (TM_from_str "1RB1LC_0RC1RB_1LD0RG_1LE---_1RG1LF_0LA0LE_1LC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC1LB_1RD0LG_1RE---_1LG1RF_0RA0RE_1RC1RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5491_21 : ~halts (TM_from_str "1RB1LC_0RC1RG_1LD1RG_0LE0RA_0RA1LF_1LG---_1RC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC1LG_1RD1LG_0RE0LA_0LA1RF_1RG---_1LC0RD") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5491_22 : ~halts (TM_from_str "1RB1LC_0RC1RG_1RD1LA_1LE0LG_1RC1LF_1LD---_0LD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC1LG_1LD1RA_1RE0RG_1LC1RF_1RD---_0RD0LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5491_23 : ~halts (TM_from_str "1RB1LC_1LA0RC_1LD0RF_1LE1LG_1LB1RE_1LE1RC_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LC_1RD0LF_1RE1RG_1RB1LE_1RE1LC_0RD---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5491_24 : ~halts (TM_from_str "1RB1LC_1LA1RD_1LB1LA_0RE0LB_0LG1RF_1RE0LA_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LD_1RB1RA_0LE0RB_0RG1LF_1LE0RA_---1RF") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
