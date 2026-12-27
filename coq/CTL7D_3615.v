(* CTL7D_3615.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3615) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3615_00 : ~halts (TM_from_str "1RB0LE_0RC0LG_1LD1RF_0LE0RD_0RG1LB_1RD---_0LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0RG_1RD1LF_0RE0LD_0LG1RB_1LD---_0RA0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3615_01 : ~halts (TM_from_str "1RB0LE_0RC0LG_1RD1LA_1RE0LE_1LF0LB_1LA1LF_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0RG_1LD1RA_1LE0RE_1RF0RB_1RA1RF_---1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3615_02 : ~halts (TM_from_str "1RB0LE_0RC0RA_0LD0RB_1LE1LA_1RF1LD_1RA1LG_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LA_0RD0LB_1RE1RA_1LF1RD_1LA1RG_---0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3615_03 : ~halts (TM_from_str "1RB0LE_0RC0RA_0LD0RG_1LA0LE_1LF---_1LD0LC_1RB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LA_0RD0LG_1RA0RE_1RF---_1RD0RC_1LB0LE") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3615_04 : ~halts (TM_from_str "1RB0LE_0RC0RA_1RD0LA_1LE0RE_1LA0LF_0RG1LG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LA_1LD0RA_1RE0LE_1RA0RF_0LG1RG_0RD---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3615_05 : ~halts (TM_from_str "1RB0LE_0RC0RA_1RD0RF_1LA0LD_1LD---_1RG0LG_0LA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LA_1LD0LF_1RA0RD_1RD---_1LG0RG_0RA1RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3615_06 : ~halts (TM_from_str "1RB0LE_0RC0RA_1RD1RG_1RE0LB_1LA0LF_0LD0RF_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LA_1LD1LG_1LE0RB_1RA0RF_0RD0LF_1RF---") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3615_07 : ~halts (TM_from_str "1RB0LE_0RC0RB_1LD0LF_1RD1LA_1LA0RA_1LF1LG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LB_1RD0RF_1LD1RA_1RA0LA_1RF1RG_0RD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3615_08 : ~halts (TM_from_str "1RB0LE_0RC0RD_1LD---_1RA0RG_1LA1LF_1LE1LA_1RF1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LD_1RD---_1LA0LG_1RA1RF_1RE1RA_1LF1RA") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3615_09 : ~halts (TM_from_str "1RB0LE_0RC0RF_0LD---_1LA1RE_1LD1LA_1RG0RA_1LE0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LF_0RD---_1RA1LE_1RD1RA_1LG0LA_1RE0LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3615_10 : ~halts (TM_from_str "1RB0LE_0RC0RF_1LD1RB_1LA---_1LA0LA_1RG0LA_0RG1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LF_1RD1LB_1RA---_1RA0RA_1LG0RA_0LG1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3615_11 : ~halts (TM_from_str "1RB0LE_0RC0RF_1LD1RE_1LA---_0RD0LG_1RA0LF_0LA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LF_1RD1LE_1RA---_0LD0RG_1LA0RF_0RA1RA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3615_12 : ~halts (TM_from_str "1RB0LE_0RC0RG_1RD0LG_1LA1RF_0LF0LC_1LA0RB_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LG_1LD0RG_1RA1LF_0RF0RC_1RA0LB_0LA---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3615_13 : ~halts (TM_from_str "1RB0LE_0RC1LA_1RD0RA_1RE1RF_0LA1LA_1RG---_1LG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1RA_1LD0LA_1LE1LF_0RA1RA_1LG---_1RG0LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3615_14 : ~halts (TM_from_str "1RB0LE_0RC1LB_1LD1RF_1LA---_1LA0LA_0RD0RG_1RB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1RB_1RD1LF_1RA---_1RA0RA_0LD0LG_1LB0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3615_15 : ~halts (TM_from_str "1RB0LE_0RC1LB_1LD1RF_1LE1RG_1RB0LD_0RG0RA_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1RB_1RD1LF_1RE1LG_1LB0RD_0LG0LA_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3615_16 : ~halts (TM_from_str "1RB0LE_0RC1LD_1LD1RE_0LA1LB_0RF1LG_1LA1LB_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1RD_1RD1LE_0RA1RB_0LF1RG_1RA1RB_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3615_17 : ~halts (TM_from_str "1RB0LE_0RC1LG_1LD0RB_0LE---_1RF1LC_1LB0RA_0LA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1RG_1RD0LB_0RE---_1LF1RC_1RB0LA_0RA1RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3615_18 : ~halts (TM_from_str "1RB0LE_0RC1RA_1LD1RG_0LA0RF_1RC1LC_---1LC_1RD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LA_1RD1LG_0RA0LF_1LC1RC_---1RC_1LD0LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3615_19 : ~halts (TM_from_str "1RB0LE_0RC1RD_0RD0RF_1LE1RF_1RA1LA_1RE1LG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LD_0LD0LF_1RE1LF_1LA1RA_1LE1RG_---0LA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3615_20 : ~halts (TM_from_str "1RB0LE_0RC1RD_0RD1RA_1LE0LG_0LE0LF_1RA1LC_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LD_0LD1LA_1RE0RG_0RE0RF_1LA1RC_1LF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3615_21 : ~halts (TM_from_str "1RB0LE_0RC1RD_1LA1RB_1LA1RF_1LA1LE_0RG1RB_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LD_1RA1LB_1RA1LF_1RA1RE_0LG1LB_---1RB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3615_22 : ~halts (TM_from_str "1RB0LE_0RC1RD_1RD0LG_1LE0RB_1LF1LD_0RC0LG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LD_1LD0RG_1RE0LB_1RF1RD_0LC0RG_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3615_23 : ~halts (TM_from_str "1RB0LE_0RC1RF_1RD0RA_1LE0RB_1LF0LD_0LA0LG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LF_1LD0LA_1RE0LB_1RF0RD_0RA0RG_0RD---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3615_24 : ~halts (TM_from_str "1RB0LE_0RC1RG_1LC1RD_0RE1LE_1LF0LA_1RB0LC_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LG_1RC1LD_0LE1RE_1RF0RA_1LB0RC_1LE---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
