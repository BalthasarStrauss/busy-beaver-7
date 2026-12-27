(* CTL7D_5529.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5529) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5529_00 : ~halts (TM_from_str "1RB1LC_1LA0RC_0RD0LF_0RE1RB_1RA---_0LG1LC_0LC1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LC_0LD0RF_0LE1LB_1LA---_0RG1RC_0RC1LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5529_01 : ~halts (TM_from_str "1RB1LC_1LA1RB_0RB0LD_1LE1LF_0LF---_0LG1LA_1RC0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LB_0LB0RD_1RE1RF_0RF---_0RG1RA_1LC0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5529_02 : ~halts (TM_from_str "1RB1LC_1LA1RB_0RB0LD_1LE1LF_0RD---_0LG1LA_1RC0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LB_0LB0RD_1RE1RF_0LD---_0RG1RA_1LC0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5529_03 : ~halts (TM_from_str "1RB1LC_1LA1RB_1LD0LA_0LE0LG_1RE0RF_0RF0RB_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LB_1RD0RA_0RE0RG_1LE0LF_0LF0LB_---0RE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5529_04 : ~halts (TM_from_str "1RB1LC_1LA1RF_1LD0LA_0LE0RD_0RF---_1RG1RB_1LC0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LF_1RD0RA_0RE0LD_0LF---_1LG1LB_1RC0LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5529_05 : ~halts (TM_from_str "1RB1LC_1LC0RA_0RB0LD_1LE---_1LF0LE_1LG1RE_1LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LA_0LB0RD_1RE---_1RF0RE_1RG1LE_1RA0RE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5529_06 : ~halts (TM_from_str "1RB1LC_1LC0RF_---1LD_1RE1LA_1RG0LF_0RE1LF_1RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LF_---1RD_1LE1RA_1LG0RF_0LE1RF_1LA1LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5529_07 : ~halts (TM_from_str "1RB1LC_1LC1RB_0LG1LD_1LE0LF_0RB---_0RF1LA_1RE0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1LB_0RG1RD_1RE0RF_0LB---_0LF1RA_1LE0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5529_08 : ~halts (TM_from_str "1RB1LC_1RC---_1RD0RF_1LE0RC_1LD1RA_1LG0RD_0LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC---_1LD0LF_1RE0LC_1RD1LA_1RG0LD_0RG1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5529_09 : ~halts (TM_from_str "1RB1LC_1RC0RF_1LD0RB_1RA0LE_1LA0LF_1RC1LG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0LF_1RD0LB_1LA0RE_1RA0RF_1LC1RG_0RC---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5529_10 : ~halts (TM_from_str "1RB1LC_1RC0RG_1LD0RB_0RB0LE_1LA0LF_0LC---_1RC1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0LG_1RD0LB_0LB0RE_1RA0RF_0RC---_1LC1RF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5529_11 : ~halts (TM_from_str "1RB1LD_0RC---_1RD0RF_1LE1LG_0RF0LD_1LA1RF_1LC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC---_1LD0LF_1RE1RG_0LF0RD_1RA1LF_1RC0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5529_12 : ~halts (TM_from_str "1RB1LD_0RC0LF_0RD1RC_1LE1LA_1LD0RC_---1LG_1RE0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0RF_0LD1LC_1RE1RA_1RD0LC_---1RG_1LE0RF") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5529_13 : ~halts (TM_from_str "1RB1LD_0RC0RB_1LC0LA_0RB0LE_1LF0LG_1LA---_0RE1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0LB_1RC0RA_0LB0RE_1RF0RG_1RA---_0LE1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5529_14 : ~halts (TM_from_str "1RB1LD_0RC1RA_1LD1RB_1LB0LE_0LF1LE_0RB1LG_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LA_1RD1LB_1RB0RE_0RF1RE_0LB1RG_0LB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5529_15 : ~halts (TM_from_str "1RB1LD_1LC0LF_1RA1LB_0RG1RE_0RD1RC_0LE1LF_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0RF_1LA1RB_0LG1LE_0LD1LC_0RE1RF_---1RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5529_16 : ~halts (TM_from_str "1RB1LD_1LC1RB_0RG1LA_1LE1RE_0LF0LC_1RC0RB_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LB_0LG1RA_1RE1LE_0RF0RC_1LC0LB_---0LF") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5529_17 : ~halts (TM_from_str "1RB1LD_1LC1RB_1LE1LA_1RG0LC_1LF1LB_1RG0RA_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LB_1RE1RA_1LG0RC_1RF1RB_1LG0LA_---0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5529_18 : ~halts (TM_from_str "1RB1LD_1LC1RD_---0RB_1LE0RG_1LC1LF_0LA0LF_0RF1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LD_---0LB_1RE0LG_1RC1RF_0RA0RF_0LF1LG") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5529_19 : ~halts (TM_from_str "1RB1LD_1RC0LB_0RD1RG_0LE1RF_1LB0RC_0RE1RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RB_0LD1LG_0RE1LF_1RB0LC_0LE1LG_1LA---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5529_20 : ~halts (TM_from_str "1RB1LD_1RC0LD_0LA0LF_---0RE_1LF1LA_0RG0LC_1RE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RD_0RA0RF_---0LE_1RF1RA_0LG0RC_1LE1LG") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5529_21 : ~halts (TM_from_str "1RB1LD_1RC0LE_1LD1RB_0RB0LA_0RB1LF_---1LG_0RA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RE_1RD1LB_0LB0RA_0LB1RF_---1RG_0LA1RB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5529_22 : ~halts (TM_from_str "1RB1LD_1RC0LG_1RD0RE_1LC1LA_1RE1RF_0RD1RF_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RG_1LD0LE_1RC1RA_1LE1LF_0LD1LF_---1RB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5529_23 : ~halts (TM_from_str "1RB1LD_1RC1RA_1LA0RB_---0LE_1LF1LE_0LA0LG_0RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LA_1RA0LB_---0RE_1RF1RE_0RA0RG_0LA0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5529_24 : ~halts (TM_from_str "1RB1LD_1RC1RF_1LA1RC_1LG1LE_0RB0LA_0LF0RC_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LF_1RA1LC_1RG1RE_0LB0RA_0RF0LC_---0RC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
