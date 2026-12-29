(* CTL7D_6351.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6351) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6351_00 : ~halts (TM_from_str "1RB1LG_1LC1RF_1LD0LB_1LE0LC_1LA0RF_1LD0RA_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LF_1RD0RB_1RE0RC_1RA0LF_1RD0LA_0LF---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6351_01 : ~halts (TM_from_str "1RB1LG_1RC0RF_0LD0LA_---0RE_1LA0RB_1RE0LG_0LE1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0LF_0RD0RA_---0LE_1RA0LB_1LE0RG_0RE1RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6351_02 : ~halts (TM_from_str "1RB1LG_1RC1RB_1LD0RC_1LF0LE_---1LA_0LD0LA_1RG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1LB_1RD0LC_1RF0RE_---1RA_0RD0RA_1LG0LB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6351_03 : ~halts (TM_from_str "1RB1RA_0LC1LG_1LD1RC_0LF0LE_0RC0LD_0RA0LG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RC1RG_1RD1LC_0RF0RE_0LC0RD_0LA0RG_---0LA") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6351_04 : ~halts (TM_from_str "1RB1RA_0RC1LD_1RD0RA_1LB1LE_---1LF_0LG0LF_1LB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC1RD_1LD0LA_1RB1RE_---1RF_0RG0RF_1RB0LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6351_05 : ~halts (TM_from_str "1RB1RA_1LC0RE_1RE0LD_1LC1LE_0RA1LF_1LG0LC_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LE_1LE0RD_1RC1RE_0LA1RF_1RG0RC_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6351_06 : ~halts (TM_from_str "1RB1RA_1LC1LE_1LD0LC_0RD0RA_1LG1LF_1RD1LE_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1RE_1RD0RC_0LD0LA_1RG1RF_1LD1RE_---0LA") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6351_07 : ~halts (TM_from_str "1RB1RA_1RC0RB_1RD0LG_1LE1LD_---1LF_1LG0LA_1LG1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LB_1LD0RG_1RE1RD_---1RF_1RG0RA_1RG1RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6351_08 : ~halts (TM_from_str "1RB1RB_0RC0LE_1LD---_0LD1RA_1LE1RF_1LG1LA_0RB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_0LC0RE_1RD---_0RD1LA_1RE1LF_1RG1RA_0LB0LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6351_09 : ~halts (TM_from_str "1RB1RB_1RC0RB_1RD0RC_1LE1LD_0LG0LF_0LF1LA_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC0LB_1LD0LC_1RE1RD_0RG0RF_0RF1RA_0RC---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6351_10 : ~halts (TM_from_str "1RB1RB_1RC0RG_1RD1RD_1RE0LA_1LF1LE_0RA0LF_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC0LG_1LD1LD_1LE0RA_1RF1RE_0LA0RF_---1LA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6351_11 : ~halts (TM_from_str "1RB1RB_1RC1RA_0RD0RC_0RE0LG_1LF---_0LF1LB_1LG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC1LA_0LD0LC_0LE0RG_1RF---_0RF1RB_1RG0LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6351_12 : ~halts (TM_from_str "1RB1RC_0RC0RF_0LD1RA_1LE0RG_1LB0LE_0RD1RC_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC0LF_0RD1LA_1RE0LG_1RB0RE_0LD1LC_1RD---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6351_13 : ~halts (TM_from_str "1RB1RC_0RC0RG_0LD1RA_1LE0RG_1LF0LE_0RC0RA_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC0LG_0RD1LA_1RE0LG_1RF0RE_0LC0LA_1RD---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6351_14 : ~halts (TM_from_str "1RB1RC_1LB0LC_0RD0LE_1RA1RG_0LF1LC_---0LA_1LE1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RB0RC_0LD0RE_1LA1LG_0RF1RC_---0RA_1RE1LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6351_15 : ~halts (TM_from_str "1RB1RD_0LB1LC_0LD0RA_0RA1LE_0LF0LG_1RA0LC_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0RB1RC_0RD0LA_0LA1RE_0RF0RG_1LA0RC_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6351_16 : ~halts (TM_from_str "1RB1RD_1LC0RB_1LF1RA_1RE---_1LB1RA_0LG1RG_1LF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LB_1RF1LA_1LE---_1RB1LA_0RG1LG_1RF0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6351_17 : ~halts (TM_from_str "1RB1RD_1LC1LE_0LC1RA_1LD0LC_0RF0RE_0RG0LD_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RE_0RC1LA_1RD0RC_0LF0LE_0LG0RD_1RC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6351_18 : ~halts (TM_from_str "1RB1RE_1LC0LB_0LD1LB_0RE---_0RF1LF_1RG0RG_1RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RB_0RD1RB_0LE---_0LF1RF_1LG0LG_1LA1RG") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6351_19 : ~halts (TM_from_str "1RB1RE_1RC0LF_1LD---_1LD1LA_0RB0RE_1LD0RG_0LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0RF_1RD---_1RD1RA_0LB0LE_1RD0LG_0RG1LA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6351_20 : ~halts (TM_from_str "1RB1RF_0LC0RD_1LA1LC_---1RE_1RA0LG_0RE1RE_0RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC0LD_1RA1RC_---1LE_1LA0RG_0LE1LE_0LA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6351_21 : ~halts (TM_from_str "1RB1RF_0LC1LD_1LF1LA_---1RE_1LC0RE_1LB1RG_1LB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC1RD_1RF1RA_---1LE_1RC0LE_1RB1LG_1RB1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6351_22 : ~halts (TM_from_str "1RB1RF_0RC0LD_1LD1RB_1LE0LG_1RF1LD_---1RG_1RD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0RD_1RD1LB_1RE0RG_1LF1RD_---1LG_1LD1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6351_23 : ~halts (TM_from_str "1RB1RF_1LC0LB_1LA1LD_1RE1LB_---0RA_1RG0RF_1LD1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RB_1RA1RD_1LE1RB_---0LA_1LG0LF_1RD1LE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6351_24 : ~halts (TM_from_str "1RB1RF_1RC1RC_1RD1RB_1LE1LD_0RF0LE_1RA0RG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1LC_1LD1LB_1RE1RD_0LF0RE_1LA0LG_---0RE") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
