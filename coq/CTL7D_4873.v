(* CTL7D_4873.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4873) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4873_00 : ~halts (TM_from_str "1RB1LB_1RC1RF_0LD1LD_1RE1LC_0RG1RA_0RC0LC_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC1LF_0RD1RD_1LE1RC_0LG1LA_0LC0RC_---1LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4873_01 : ~halts (TM_from_str "1RB1LB_1RC1RF_0LD1LD_1RE1LC_0RG1RA_1RE0LC_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC1LF_0RD1RD_1LE1RC_0LG1LA_1LE0RC_---1LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4873_02 : ~halts (TM_from_str "1RB1LB_1RC1RG_0LD0RF_1RE1LD_1RA0LE_1LC0RD_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC1LG_0RD0LF_1LE1RD_1LA0RE_1RC0LD_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4873_03 : ~halts (TM_from_str "1RB1LC_0LA0RA_0RD1LE_0RB0RE_1RD0LF_1LE0LG_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA0LA_0LD1RE_0LB0LE_1LD0RF_1RE0RG_1RF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4873_04 : ~halts (TM_from_str "1RB1LC_0LA0RD_1LA0LA_0LG1RE_1LA1RF_0RA1RD_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA0LD_1RA0RA_0RG1LE_1RA1LF_0LA1LD_---0LC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4873_05 : ~halts (TM_from_str "1RB1LC_0LA0RD_1LA0RG_1RG1RE_1LA1RF_0RA1RD_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA0LD_1RA0LG_1LG1LE_1RA1LF_0LA1LD_---1RB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4873_06 : ~halts (TM_from_str "1RB1LC_0LA1LD_1LA0LA_0RE1RD_1LF1RF_0RG1RB_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1RD_1RA0RA_0LE1LD_1RF1LF_0LG1LB_---1LC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4873_07 : ~halts (TM_from_str "1RB1LC_0LC0LF_1LG1LD_1RE1LA_1RA0RF_1RE1RB_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RC0RF_1RG1RD_1LE1RA_1LA0LF_1LE1LB_---0RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4873_08 : ~halts (TM_from_str "1RB1LC_0LC0RD_1RE1LA_1RE0LA_1RF0LC_1RA1RG_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RC0LD_1LE1RA_1LE0RA_1LF0RC_1LA1LG_---1LD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4873_09 : ~halts (TM_from_str "1RB1LC_0LC0RD_1RE1LA_1RE0LA_1RF1LB_1RA1RG_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RC0LD_1LE1RA_1LE0RA_1LF1RB_1LA1LG_---1LD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4873_10 : ~halts (TM_from_str "1RB1LC_0LC0RE_0LD1LC_1RA0LD_0LF1RF_1RG1LD_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RC0LE_0RD1RC_1LA0RD_0RF1LF_1LG1RD_0LD---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4873_11 : ~halts (TM_from_str "1RB1LC_0LC0RF_1RD1LC_1RG1LE_1RA0LE_0LF1RD_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RC0LF_1LD1RC_1LG1RE_1LA0RE_0RF1LD_0LE---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4873_12 : ~halts (TM_from_str "1RB1LC_0RC---_1LD0RD_0LA1RE_0RF0RG_1RB0RC_0RG0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC---_1RD0LD_0RA1LE_0LF0LG_1LB0LC_0LG0RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4873_13 : ~halts (TM_from_str "1RB1LC_0RC0LA_0RD0LD_1RE1RF_1RF---_1LG1RB_1LC1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC0RA_0LD0RD_1LE1LF_1LF---_1RG1LB_1RC1RF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4873_14 : ~halts (TM_from_str "1RB1LC_0RC0LD_1LD0RD_0LA1RE_0RF0RB_1RG0RC_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC0RD_1RD0LD_0RA1LE_0LF0LB_1LG0LC_0RA---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4873_15 : ~halts (TM_from_str "1RB1LC_0RC0RE_0LD0LA_1LE0LD_1RB1RF_---1RG_1LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC0LE_0RD0RA_1RE0RD_1LB1LF_---1LG_1RA0RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4873_16 : ~halts (TM_from_str "1RB1LC_0RC0RE_1LD1RF_1LA0LC_0RC1RB_1RG0LG_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC0LE_1RD1LF_1RA0RC_0LC1LB_1LG0RG_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4873_17 : ~halts (TM_from_str "1RB1LC_0RC1LF_1LD0RB_0LE---_1RA1LA_0LG1LB_1RB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC1RF_1RD0LB_0RE---_1LA1RA_0RG1RB_1LB0RA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4873_18 : ~halts (TM_from_str "1RB1LC_1LA0LC_1LD1RG_0LE0LB_1RF1RB_1RA---_0RC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0RC_1RD1LG_0RE0RB_1LF1LB_1LA---_0LC0LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4873_19 : ~halts (TM_from_str "1RB1LC_1LA0LD_1LB1LC_1LC0RE_1RF0LG_1RG0RD_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0RD_1RB1RC_1RC0LE_1LF0RG_1LG0LD_1LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4873_20 : ~halts (TM_from_str "1RB1LC_1LA0LE_1RD0LA_1RE1LE_---1RF_0RG1RB_1LC1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0RE_1LD0RA_1LE1RE_---1LF_0LG1LB_1RC1LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4873_21 : ~halts (TM_from_str "1RB1LC_1LA0RC_1RD1LG_1LE0RD_1LF1RA_0LE0RD_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LC_1LD1RG_1RE0LD_1RF1LA_0RE0LD_0RA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4873_22 : ~halts (TM_from_str "1RB1LC_1LA0RD_1LA0LG_0RF0RE_0RG1LA_1RA0RC_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LD_1RA0RG_0LF0LE_0LG1RA_1LA0LC_0RA---") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4873_23 : ~halts (TM_from_str "1RB1LC_1LA0RD_1LA0LG_0RF0RE_1RB1LA_1RA0RC_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LD_1RA0RG_0LF0LE_1LB1RA_1LA0LC_0RA---") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4873_24 : ~halts (TM_from_str "1RB1LC_1LA0RD_1LB---_0LE1RE_1LF0RB_1LG1LE_1LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LD_1RB---_0RE1LE_1RF0LB_1RG1RE_1RA0RF") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
