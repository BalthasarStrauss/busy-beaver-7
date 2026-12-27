(* CTL7D_2899.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2899) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2899_00 : ~halts (TM_from_str "1RB0RF_0RC0LD_1RD0LC_1LE1RA_1LC1LE_0RG0RE_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0RD_1LD0RC_1RE1LA_1RC1RE_0LG0LE_0RD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2899_01 : ~halts (TM_from_str "1RB0RF_0RC0RG_1LD0LB_1LE0LC_1RA1LD_---1RA_1RG0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0LG_1RD0RB_1RE0RC_1LA1RD_---1LA_1LG0LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2899_02 : ~halts (TM_from_str "1RB0RF_0RC1LE_1RD0LD_0RE1LG_1LF1RD_1LA0RB_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC1RE_1LD0RD_0LE1RG_1RF1LD_1RA0LB_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2899_03 : ~halts (TM_from_str "1RB0RF_0RC1RA_0RD1RE_1LB1RA_1LF1LG_1LC0LE_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC1LA_0LD1LE_1RB1LA_1RF1RG_1RC0RE_---0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2899_04 : ~halts (TM_from_str "1RB0RF_0RC1RD_1LC1RD_0LF1LE_1LB0LE_1RA1RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC1LD_1RC1LD_0RF1RE_1RB0RE_1LA1LG_1LA---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2899_05 : ~halts (TM_from_str "1RB0RF_0RC1RF_1RD0RG_0LE1LA_1LF1LD_1RA0LD_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC1LF_1LD0LG_0RE1RA_1RF1RD_1LA0RD_1LE---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2899_06 : ~halts (TM_from_str "1RB0RF_0RC1RG_1LD---_1LE---_1LA1LF_1RA0LE_1RF0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC1LG_1RD---_1RE---_1RA1RF_1LA0RE_1LF0LE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2899_07 : ~halts (TM_from_str "1RB0RF_1LB0RC_1LE0LD_1LC0LG_0RA1LC_1LF1RA_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RB0LC_1RE0RD_1RC0RG_0LA1RC_1RF1LA_1RD---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2899_08 : ~halts (TM_from_str "1RB0RF_1LC---_0LA0LD_1RE0LE_0RF1LG_1LC1RE_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC---_0RA0RD_1LE0RE_0LF1RG_1RC1LE_---0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2899_09 : ~halts (TM_from_str "1RB0RF_1LC0LC_1LD1LC_0RE1LA_---1RA_1RE1RG_1RB0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RC_1RD1RC_0LE1RA_---1LA_1LE1LG_1LB0LC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2899_10 : ~halts (TM_from_str "1RB0RF_1LC0LC_1RD0LB_1RG1RE_1LA0RF_1LB1RD_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RC_1LD0RB_1LG1LE_1RA0LF_1RB1LD_0RA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2899_11 : ~halts (TM_from_str "1RB0RF_1LC0LF_0RA0LD_0LE1LD_0LB1RB_1RC0RG_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RF_0LA0RD_0RE1RD_0RB1LB_1LC0LG_1RC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2899_12 : ~halts (TM_from_str "1RB0RF_1LC0RA_1LA0LD_0RE0LC_1LB1RG_---1RD_0LC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LA_1RA0RD_0LE0RC_1RB1LG_---1LD_0RC1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2899_13 : ~halts (TM_from_str "1RB0RF_1LC0RB_0LE1LD_1LA0LG_0RA1LF_0LC0LF_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LB_0RE1RD_1RA0RG_0LA1RF_0RC0RF_0RA---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2899_14 : ~halts (TM_from_str "1RB0RF_1LC0RC_0RA0LD_1LE---_1LB0LD_1LD1RG_1RB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LC_0LA0RD_1RE---_1RB0RD_1RD1LG_1LB0LG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2899_15 : ~halts (TM_from_str "1RB0RF_1LC0RC_1RA0LD_1LE0LE_1RB0LF_1RB0LG_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LC_1LA0RD_1RE0RE_1LB0RF_1LB0RG_1LE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2899_16 : ~halts (TM_from_str "1RB0RF_1LC0RD_0LD0LD_1LE0RG_1RA0RC_1RE0LE_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LD_0RD0RD_1RE0LG_1LA0LC_1LE0RE_0RB---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2899_17 : ~halts (TM_from_str "1RB0RF_1LC0RD_0LD1LC_1RA0LE_0RC1LD_1LC1RG_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LD_0RD1RC_1LA0RE_0LC1RD_1RC1LG_---0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2899_18 : ~halts (TM_from_str "1RB0RF_1LC0RG_0LE1LD_1LB0LC_1RF0LA_0RA0LE_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LG_0RE1RD_1RB0RC_1LF0RA_0LA0RE_---0LE") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2899_19 : ~halts (TM_from_str "1RB0RF_1LC1LB_0LE0RD_1LG1LC_1LF0LD_1RA1LF_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RB_0RE0LD_1RG1RC_1RF0RD_1LA1RF_---1RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2899_20 : ~halts (TM_from_str "1RB0RF_1LC1LF_1LD0LC_0LE0LB_1LA1LA_1LB1RG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RF_1RD0RC_0RE0RB_1RA1RA_1RB1LG_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2899_21 : ~halts (TM_from_str "1RB0RF_1LC1LG_---0LD_1RE0LE_0RF1LC_1LA0RG_0LD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RG_---0RD_1LE0RE_0LF1RC_1RA0LG_0RD0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2899_22 : ~halts (TM_from_str "1RB0RF_1LC1LG_1LD0LB_0RE0LB_---0LF_1RA0LB_0LE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RG_1RD0RB_0LE0RB_---0RF_1LA0RB_0RE0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2899_23 : ~halts (TM_from_str "1RB0RF_1LC1RA_---0LD_0RE1LG_1LF0LB_1RA0LE_1LF1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LA_---0RD_0LE1RG_1RF0RB_1LA0RE_1RF1RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2899_24 : ~halts (TM_from_str "1RB0RF_1LC1RA_1LA1LD_0LE0LC_0LB0LG_1RC1RB_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LA_1RA1RD_0RE0RC_0RB0RG_1LC1LB_---1LC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
