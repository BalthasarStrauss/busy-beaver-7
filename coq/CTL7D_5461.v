(* CTL7D_5461.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5461) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5461_00 : ~halts (TM_from_str "1RB1RE_1LC0LA_1RG0LD_0RE1LB_1LD0RF_---1RA_1LA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RA_1LG0RD_0LE1RB_1RD0LF_---1LA_1RA1LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5461_01 : ~halts (TM_from_str "1RB1RE_1LC0LC_0RD1LB_0RA1RD_1RF0LD_---1RG_1LA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RC_0LD1RB_0LA1LD_1LF0RD_---1LG_1RA0LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5461_02 : ~halts (TM_from_str "1RB1RE_1LC0LF_1LD1LC_0RA0LC_---1RF_1RG0LG_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RF_1RD1RC_0LA0RC_---1LF_1LG0RG_0LA1LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5461_03 : ~halts (TM_from_str "1RB1RE_1LC0LG_0LC0LD_0LE1LF_0RF0RB_1RA1RB_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RG_0RC0RD_0RE1RF_0LF0LB_1LA1LB_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5461_04 : ~halts (TM_from_str "1RB1RE_1LC0RE_1LD1RD_1LF0RE_1LB0RB_0LG1RA_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LE_1RD1LD_1RF0LE_1RB0LB_0RG1LA_0RC---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5461_05 : ~halts (TM_from_str "1RB1RE_1LC0RF_1RG1LD_0RA0LA_0LE1LB_---1RG_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LF_1LG1RD_0LA0RA_0RE1RB_---1LG_1LA0RD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5461_06 : ~halts (TM_from_str "1RB1RE_1LC1RA_0RB0LD_0LB0LC_1LA0RF_0RE1RG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LA_0LB0RD_0RB0RC_1RA0LF_0LE1LG_0LD---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5461_07 : ~halts (TM_from_str "1RB1RE_1LC1RA_1RA0LD_1RD0LB_0RF0RG_1LA---_0RC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LA_1LA0RD_1LD0RB_0LF0LG_1RA---_0LC1LG") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5461_08 : ~halts (TM_from_str "1RB1RE_1RC1RG_1LD0LF_0LC1RA_1LC0RE_0RA1LF_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC1LG_1RD0RF_0RC1LA_1RC0LE_0LA1RF_1RD---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5461_09 : ~halts (TM_from_str "1RB1RF_0LC0RG_1LE0RD_0LB---_1LF0LE_0RG0LD_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC0LG_1RE0LD_0RB---_1RF0RE_0LG0RD_0LA1LG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5461_10 : ~halts (TM_from_str "1RB1RF_0LC1LE_1RG1RD_1LB0RD_0RA1RD_1RC0LB_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC1RE_1LG1LD_1RB0LD_0LA1LD_1LC0RB_1RF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5461_11 : ~halts (TM_from_str "1RB1RF_0RC1LB_1LD1LG_1LE---_0LF1LC_1RA0LB_0RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC1RB_1RD1RG_1RE---_0RF1RC_1LA0RB_0LA0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5461_12 : ~halts (TM_from_str "1RB1RF_1LC0RA_0RE0LD_0LB0LA_1RD0RE_0LD1RG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LA_0LE0RD_0RB0RA_1LD0LE_0RD1LG_---0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5461_13 : ~halts (TM_from_str "1RB1RF_1LC0RD_1LA1LC_0LG1RE_1RD0LF_0RE1LF_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LD_1RA1RC_0RG1LE_1LD0RF_0LE1RF_---1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5461_14 : ~halts (TM_from_str "1RB1RF_1LC1LC_1LD1LB_1RE0LG_0RA1LA_---1RD_0RF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RC_1RD1RB_1LE0RG_0LA1RA_---1LD_0LF1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5461_15 : ~halts (TM_from_str "1RB1RF_1LC1LE_1RD0LB_0LG1RE_0RA0RC_0RD1LC_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RE_1LD0RB_0RG1LE_0LA0LC_0LD1RC_0RF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5461_16 : ~halts (TM_from_str "1RB1RF_1LC1RD_0RE1LD_1RE0LC_1RA0LD_0RG---_1LA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LD_0LE1RD_1LE0RC_1LA0RD_0LG---_1RA1LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5461_17 : ~halts (TM_from_str "1RB1RF_1LC1RD_1LD1LC_0RE0LE_0LG0RA_---1RB_1RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LD_1RD1RC_0LE0RE_0RG0LA_---1LB_1LA0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5461_18 : ~halts (TM_from_str "1RB1RF_1LC1RF_1LG1LD_1LE---_1RB1LG_0RA0LE_0LC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LF_1RG1RD_1RE---_1LB1RG_0LA0RE_0RC0LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5461_19 : ~halts (TM_from_str "1RB1RF_1RC---_1LD1RA_0RA1LE_0LF0RD_0RB0LG_0LB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC---_1RD1LA_0LA1RE_0RF0LD_0LB0RG_0RB0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5461_20 : ~halts (TM_from_str "1RB1RG_0RC1LD_1RD0RE_1LB0LF_0RF1RF_1RA0LD_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC1RD_1LD0LE_1RB0RF_0LF1LF_1LA0RD_---0RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5461_21 : ~halts (TM_from_str "1RB1RG_1LC0LF_1RB0RD_1LE1RD_0RA1LB_0LB1LD_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RF_1LB0LD_1RE1LD_0LA1RB_0RB1RD_---0LE") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5461_22 : ~halts (TM_from_str "1RB1RG_1LC0RF_0LD0LC_0RE1LA_0RA---_1LB1LG_1RD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LF_0RD0RC_0LE1RA_0LA---_1RB1RG_1LD0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5461_23 : ~halts (TM_from_str "1RB1RG_1LC0RF_0LE1LD_0LB0LD_1RA1RE_1RA1RB_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LF_0RE1RD_0RB0RD_1LA1LE_1LA1LB_---1RE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5461_24 : ~halts (TM_from_str "1RB1RG_1LC1LE_0RG0LD_1RE0RA_0LF1RD_---0LB_1LB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RE_0LG0RD_1LE0LA_0RF1LD_---0RB_1RB1LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
