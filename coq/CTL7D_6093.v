(* CTL7D_6093.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6093) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6093_00 : ~halts (TM_from_str "1RB0RF_0LB1RC_1LB1RD_0RC0RE_1LE0RA_1RG0RD_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RB1LC_1RB1LD_0LC0LE_1RE0LA_1LG0LD_1RA---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6093_01 : ~halts (TM_from_str "1RB0RF_0LB1RC_1RD1RG_1LE0LD_1RA0LD_0RG---_0LA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RB1LC_1LD1LG_1RE0RD_1LA0RD_0LG---_0RA0LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6093_02 : ~halts (TM_from_str "1RB0RF_0RC0RC_1LD1RC_1LE1LA_1LF0LA_0RB1LG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0LC_1RD1LC_1RE1RA_1RF0RA_0LB1RG_0RD---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6093_03 : ~halts (TM_from_str "1RB0RF_0RC0RE_1LD---_0LD1RA_1LE0RA_1LA0RG_0RC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0LE_1RD---_0RD1LA_1RE0LA_1RA0LG_0LC0LE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6093_04 : ~halts (TM_from_str "1RB0RF_0RC1LE_1LD---_0LD1RA_1LG0RA_1LC0RG_0RB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC1RE_1RD---_0RD1LA_1RG0LA_1RC0LG_0LB0LF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6093_05 : ~halts (TM_from_str "1RB0RF_1LC0RA_0RD1LC_1RE0LC_1LF1RD_---0LG_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LA_0LD1RC_1LE0RC_1RF1LD_---0RG_1RA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6093_06 : ~halts (TM_from_str "1RB0RF_1LC0RA_1LE0LD_0RB0LC_1LA1RA_0LF0LG_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LA_1RE0RD_0LB0RC_1RA1LA_0RF0RG_1RD---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6093_07 : ~halts (TM_from_str "1RB0RF_1LC0RA_1LF0LD_1LE1LG_0RB1LB_1RA0LB_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LA_1RF0RD_1RE1RG_0LB1RB_1LA0RB_1RD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6093_08 : ~halts (TM_from_str "1RB0RF_1LC0RB_1LD1LA_0LC0LE_1RF0RA_1RD0LG_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LB_1RD1RA_0RC0RE_1LF0LA_1LD0RG_1RF---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6093_09 : ~halts (TM_from_str "1RB0RF_1LC0RD_1RE0LD_0RE1LE_1RA0LG_1RC---_1LC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LD_1LE0RD_0LE1RE_1LA0RG_1LC---_1RC0RG") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6093_10 : ~halts (TM_from_str "1RB0RF_1LC1LA_0LE1LD_1LB0LD_0RF---_1LA0RG_0RD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RA_0RE1RD_1RB0RD_0LF---_1RA0LG_0LD1LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6093_11 : ~halts (TM_from_str "1RB0RF_1LC1LF_0RA0LD_0LE0LD_0RC1LD_1RA1LG_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RF_0LA0RD_0RE0RD_0LC1RD_1LA1RG_0RB---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6093_12 : ~halts (TM_from_str "1RB0RF_1LC1RA_0RB1LD_0LE0RE_0LC0LE_0RA0RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LA_0LB1RD_0RE0LE_0RC0RE_0LA0LG_0LA---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6093_13 : ~halts (TM_from_str "1RB0RF_1LC1RC_1RE0LD_1LE0LB_0RA0LC_1RG---_0RE1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LC_1LE0RD_1RE0RB_0LA0RC_1LG---_0LE1LD") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6093_14 : ~halts (TM_from_str "1RB0RF_1LC1RG_1LE0LD_0LC0LB_0RA---_1LA0RG_0RA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LG_1RE0RD_0RC0RB_0LA---_1RA0LG_0LA1RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6093_15 : ~halts (TM_from_str "1RB0RF_1RC---_1RD0LC_1LE0LF_1RF1LD_1RD0RG_0LA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC---_1LD0RC_1RE0RF_1LF1RD_1LD0LG_0RA1LA") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6093_16 : ~halts (TM_from_str "1RB0RF_1RC0RF_0LD1RD_---0RE_1LE0LA_0RB0LG_1LG1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LF_0RD1LD_---0LE_1RE0RA_0LB0RG_1RG1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6093_17 : ~halts (TM_from_str "1RB0RF_1RC1RA_0LC1RD_1LE1LD_0RA0LD_1RG1LF_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1LA_0RC1LD_1RE1RD_0LA0RD_1LG1RF_---0LB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6093_18 : ~halts (TM_from_str "1RB0RF_1RC1RA_0LD1RD_0RA1LE_---0LF_0LD0LG_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1LA_0RD1LD_0LA1RE_---0RF_0RD0RG_1LA0RD") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6093_19 : ~halts (TM_from_str "1RB0RF_1RC1RA_1LD1LC_1RB1LE_---0LA_0LG1LF_0RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1LA_1RD1RC_1LB1RE_---0RA_0RG1RF_0LA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6093_20 : ~halts (TM_from_str "1RB0RG_0LC1LB_1LD1RC_0RF1LE_0LD0RG_1RC---_1LB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC1RB_1RD1LC_0LF1RE_0RD0LG_1LC---_1RB1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6093_21 : ~halts (TM_from_str "1RB0RG_0LC1RA_1RD0RD_1LE1RC_0LC1LF_0RC0LB_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC1LA_1LD0LD_1RE1LC_0RC1RF_0LC0RB_---1LE") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6093_22 : ~halts (TM_from_str "1RB0RG_0RC0RE_1LD---_0LD1RA_1LF0RA_1LE0RA_1LA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0LE_1RD---_0RD1LA_1RF0LA_1RE0LA_1RA0LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6093_23 : ~halts (TM_from_str "1RB0RG_0RC1LD_1LB1RC_0LE0LF_---1RF_0LA1LA_0RC1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1RD_1RB1LC_0RE0RF_---1LF_0RA1RA_0LC1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6093_24 : ~halts (TM_from_str "1RB0RG_0RC1RA_1LD0RE_0LE1LC_0RF1LD_1RB---_1RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1LA_1RD0LE_0RE1RC_0LF1RD_1LB---_1LA0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
