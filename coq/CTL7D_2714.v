(* CTL7D_2714.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2714) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2714_00 : ~halts (TM_from_str "1RB0RE_0RC---_1RD0RC_1LE0LF_1RA0LD_1LG1LD_0RF1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC---_1LD0LC_1RE0RF_1LA0RD_1RG1RD_0LF1RE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2714_01 : ~halts (TM_from_str "1RB0RE_0RC0LD_0LD---_1LE1LG_1RA1RF_1RA1LD_0LB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0RD_0RD---_1RE1RG_1LA1LF_1LA1RD_0RB1RA") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2714_02 : ~halts (TM_from_str "1RB0RE_0RC1LD_1LD---_1LE0LB_1RG0LF_1LD0RA_1RF1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC1RD_1RD---_1RE0RB_1LG0RF_1RD0LA_1LF1LG") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2714_03 : ~halts (TM_from_str "1RB0RE_0RC1LF_1LD1RD_1RA0LD_0LC1LB_0LB1LG_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC1RF_1RD1LD_1LA0RD_0RC1RB_0RB1RG_---0LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2714_04 : ~halts (TM_from_str "1RB0RE_0RC1RB_0RD1RG_1LD1RA_1RC0LF_1LE0LE_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC1LB_0LD1LG_1RD1LA_1LC0RF_1RE0RE_1LD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2714_05 : ~halts (TM_from_str "1RB0RE_0RC1RB_1LD1LF_1RE1LD_0RG0LC_1RA1LC_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC1LB_1RD1RF_1LE1RD_0LG0RC_1LA1RC_---1LB") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2714_06 : ~halts (TM_from_str "1RB0RE_1LC---_1LD0RD_0RA1LE_0LF0LG_1LC0LF_1RG1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC---_1RD0LD_0LA1RE_0RF0RG_1RC0RF_1LG1LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2714_07 : ~halts (TM_from_str "1RB0RE_1LC0LB_1LB1LD_1RA1LB_---1RF_1RD1RG_0RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RB_1RB1RD_1LA1RB_---1LF_1LD1LG_0LA1RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2714_08 : ~halts (TM_from_str "1RB0RE_1LC0LC_1LD0LB_1RA1RD_1RG1RF_0RE---_1RC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RC_1RD0RB_1LA1LD_1LG1LF_0LE---_1LC1LG") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2714_09 : ~halts (TM_from_str "1RB0RE_1LC0LE_1RA0LD_0LB0RG_0RA1RF_0RG---_0RC1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RE_1LA0RD_0RB0LG_0LA1LF_0LG---_0LC1LD") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2714_10 : ~halts (TM_from_str "1RB0RE_1LC0LG_0RE1LD_1LB1LA_1LB1RF_0RE1RA_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RG_0LE1RD_1RB1RA_1RB1LF_0LE1LA_---0RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2714_11 : ~halts (TM_from_str "1RB0RE_1LC0RA_1LA1LD_1LC0LG_0RF0LD_0RA1RE_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LA_1RA1RD_1RC0RG_0LF0RD_0LA1LE_0RB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2714_12 : ~halts (TM_from_str "1RB0RE_1LC0RD_0RE0LD_1LC1LF_1RG1RA_1LD1LB_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LD_0LE0RD_1RC1RF_1LG1LA_1RD1RB_---1LF") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2714_13 : ~halts (TM_from_str "1RB0RE_1LC0RD_1LD0LC_0LE1LD_1RF0LE_1RA1RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LD_1RD0RC_0RE1RD_1LF0RE_1LA1LG_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2714_14 : ~halts (TM_from_str "1RB0RE_1LC1LB_0LD0LC_1LE1RG_1RF---_1RG0RD_1RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RB_0RD0RC_1RE1LG_1LF---_1LG0LD_1LA1LG") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2714_15 : ~halts (TM_from_str "1RB0RE_1LC1LB_0RC0LD_1LE0LF_1RA1LE_1LC1LG_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RB_0LC0RD_1RE0RF_1LA1RE_1RC1RG_---0LD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2714_16 : ~halts (TM_from_str "1RB0RE_1LC1LG_0RA1LD_0LB0LD_1RC1RF_0LA---_1LE1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RG_0LA1RD_0RB0RD_1LC1LF_0RA---_1RE1LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2714_17 : ~halts (TM_from_str "1RB0RE_1LC1RB_1RA1LD_1LB0LC_0LD1LF_0RG0RC_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LB_1LA1RD_1RB0RC_0RD1RF_0LG0LC_---0LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2714_18 : ~halts (TM_from_str "1RB0RE_1LC1RG_1LA0RD_0RB1LE_1RF0LD_0RA0LE_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LG_1RA0LD_0LB1RE_1LF0RD_0LA0RE_---1LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2714_19 : ~halts (TM_from_str "1RB0RE_1RC0LF_1RD1LF_1RE1LF_0LD0RG_1LB0LC_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0RF_1LD1RF_1LE1RF_0RD0LG_1RB0RC_1LA---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2714_20 : ~halts (TM_from_str "1RB0RE_1RC0RF_0LD0RG_1LE0RC_1LF0LD_1RB0LE_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0LF_0RD0LG_1RE0LC_1RF0RD_1LB0RE_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2714_21 : ~halts (TM_from_str "1RB0RE_1RC1LA_0LD0RG_0LE1LD_1RF0LD_1LG---_0RA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1RA_0RD0LG_0RE1RD_1LF0RD_1RG---_0LA1RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2714_22 : ~halts (TM_from_str "1RB0RE_1RC1RA_0LD0RG_1RB0LE_1RD0LF_1RG1LE_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1LA_0RD0LG_1LB0RE_1LD0RF_1LG1RE_1RD---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2714_23 : ~halts (TM_from_str "1RB0RF_0LC0LE_0LD1LC_1RA1LB_---0RD_0RF0RG_0LG1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC0RE_0RD1RC_1LA1RB_---0LD_0LF0LG_0RG1RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2714_24 : ~halts (TM_from_str "1RB0RF_0LC1RE_1LD1LC_0RB1LG_0LA1RB_0RE---_1LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC1LE_1RD1RC_0LB1RG_0RA1LB_0LE---_1RA0RD") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
