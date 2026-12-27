(* CTL7D_2970.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2970) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2970_00 : ~halts (TM_from_str "1RB0RF_1LC0RE_1LD1LC_1LA0RA_---0RA_1LD1RG_0LG0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LE_1RD1RC_1RA0LA_---0LA_1RD1LG_0RG0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2970_01 : ~halts (TM_from_str "1RB0RF_1LC0RG_---0LD_0RE1LD_1LF0LA_1RA0LF_0RC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LG_---0RD_0LE1RD_1RF0RA_1LA0RF_0LC0RD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2970_02 : ~halts (TM_from_str "1RB0RF_1LC0RG_0LD1LB_1RE1LA_1RA---_0LD1RB_0RD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LG_0RD1RB_1LE1RA_1LA---_0RD1LB_0LD0RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2970_03 : ~halts (TM_from_str "1RB0RF_1LC0RG_1LD0LB_0LE0LC_1LF0RE_1RA0LC_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LG_1RD0RB_0RE0RC_1RF0LE_1LA0RC_1LE---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2970_04 : ~halts (TM_from_str "1RB0RF_1LC0RG_1RA0LD_0LE0RG_1LC0LF_0RA0RB_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LG_1LA0RD_0RE0LG_1RC0RF_0LA0LB_0LC---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2970_05 : ~halts (TM_from_str "1RB0RF_1LC1LB_1RB1LD_1LE0LD_1RA1RE_1LE1RG_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RB_1LB1RD_1RE0RD_1LA1LE_1RE1LG_---0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2970_06 : ~halts (TM_from_str "1RB0RF_1LC1LE_1RF1LD_0RB1LA_0RA---_0LG1LF_1RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RE_1LF1RD_0LB1RA_0LA---_0RG1RF_1LD0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2970_07 : ~halts (TM_from_str "1RB0RF_1LC1RA_0LF1LD_0RE0LE_0RG0LB_1RA0LG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LA_0RF1RD_0LE0RE_0LG0RB_1LA0RG_0RA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2970_08 : ~halts (TM_from_str "1RB0RF_1LC1RB_1LE0LD_1LA0RB_1RD0LF_0LG0LD_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LB_1RE0RD_1RA0LB_1LD0RF_0RG0RD_---0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2970_09 : ~halts (TM_from_str "1RB0RF_1LC1RE_---0LD_1LA1LD_1RA1RE_1RG0LD_0LB1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LE_---0RD_1RA1RD_1LA1LE_1LG0RD_0RB1LC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2970_10 : ~halts (TM_from_str "1RB0RF_1LC1RE_0LA0LD_1RE0LE_0RB0LG_1LC---_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LE_0RA0RD_1LE0RE_0LB0RG_1RC---_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2970_11 : ~halts (TM_from_str "1RB0RF_1LC1RG_0LD0LC_1RE1RB_1LF---_1RA1LF_1LA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LG_0RD0RC_1LE1LB_1RF---_1LA1RF_1RA1LD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2970_12 : ~halts (TM_from_str "1RB0RF_1LC1RG_1LE0LD_1LE---_0LF1LB_1RG0LD_0RA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LG_1RE0RD_1RE---_0RF1RB_1LG0RD_0LA0LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2970_13 : ~halts (TM_from_str "1RB0RF_1RC0LF_0RD---_1LE0RA_1LF1LG_0LB1LE_0LE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0RF_0LD---_1RE0LA_1RF1RG_0RB1RE_0RE0LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2970_14 : ~halts (TM_from_str "1RB0RF_1RC0RD_1RD0LC_0LE0RE_1LA1LC_1RG1RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LD_1LD0RC_0RE0LE_1RA1RC_1LG1LG_1LA---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2970_15 : ~halts (TM_from_str "1RB0RF_1RC0RF_0RD---_1LE1LF_1RA0LG_1RG0RE_1LD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LF_0LD---_1RE1RF_1LA0RG_1LG0LE_1RD0RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2970_16 : ~halts (TM_from_str "1RB0RF_1RC0RG_0RD0LA_1LE---_1LF0LC_1RA0LE_1RF1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LG_0LD0RA_1RE---_1RF0RC_1LA0RE_1LF1RB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2970_17 : ~halts (TM_from_str "1RB0RF_1RC1LE_0LD1RF_---1LB_1LB1LC_0RA0LG_0LC0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1RE_0RD1LF_---1RB_1RB1RC_0LA0RG_0RC0LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2970_18 : ~halts (TM_from_str "1RB0RF_1RC1LG_1LD0RA_---1LE_1RC0LB_1RD0LA_0LB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1RG_1RD0LA_---1RE_1LC0RB_1LD0RA_0RB0RE") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2970_19 : ~halts (TM_from_str "1RB0RF_1RC1LG_1LD0RA_---1LE_1RC0LB_1RD0LA_1RB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1RG_1RD0LA_---1RE_1LC0RB_1LD0RA_1LB0RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2970_20 : ~halts (TM_from_str "1RB0RF_1RC1RA_0LD0LG_0RA0RE_1LF---_0RG1LB_0RE1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1LA_0RD0RG_0LA0LE_1RF---_0LG1RB_0LE1RC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2970_21 : ~halts (TM_from_str "1RB0RF_1RC1RB_1RD1RA_1LE1LG_0RC1LE_0RB0LB_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1LB_1LD1LA_1RE1RG_0LC1RE_0LB0RB_---0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2970_22 : ~halts (TM_from_str "1RB0RG_0LB0RC_1RD0RA_1RE0RE_1LF1LA_1LA0LE_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RB0LC_1LD0LA_1LE0LE_1RF1RA_1RA0RE_---0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2970_23 : ~halts (TM_from_str "1RB0RG_0LB1LC_0LD1LC_1RE0LE_1RF1LG_1LB1LA_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RB1RC_0RD1RC_1LE0RE_1LF1RG_1RB1RA_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2970_24 : ~halts (TM_from_str "1RB0RG_0LC0RC_1RE0LD_1LC1LD_0RF0RA_0RA1RA_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC0LC_1LE0RD_1RC1RD_0LF0LA_0LA1LA_0RF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
