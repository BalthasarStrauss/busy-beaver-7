(* CTL7D_4042.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4042) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4042_00 : ~halts (TM_from_str "1RB0RE_1LC---_1RD1LD_1RA1LE_1LF0RF_1LD1LG_0LC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC---_1LD1RD_1LA1RE_1RF0LF_1RD1RG_0RC0RD") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4042_01 : ~halts (TM_from_str "1RB0RE_1LC0LB_---1LD_1RA0LB_1RF1RF_1RG0LF_0RD1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RB_---1RD_1LA0RB_1LF1LF_1LG0RF_0LD1LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4042_02 : ~halts (TM_from_str "1RB0RE_1LC0LE_1RA0LD_0LB0RG_0RA1RF_1LG---_0RC1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RE_1LA0RD_0RB0LG_0LA1LF_1RG---_0LC1LD") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4042_03 : ~halts (TM_from_str "1RB0RE_1LC0RA_1LE1LD_1LC1LG_1RF1RD_---1RA_0RE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LA_1RE1RD_1RC1RG_1LF1LD_---1LA_0LE0RC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4042_04 : ~halts (TM_from_str "1RB0RE_1LC0RE_0LD0LD_1LA0LC_1RF1RA_1LA0RG_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LE_0RD0RD_1RA0RC_1LF1LA_1RA0LG_1LE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4042_05 : ~halts (TM_from_str "1RB0RE_1LC0RF_1LA0LD_1LE1LA_1RA0LF_1LC0RG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LF_1RA0RD_1RE1RA_1LA0RF_1RC0LG_0LE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4042_06 : ~halts (TM_from_str "1RB0RE_1LC0RG_0LE1LD_0RE---_1RF0LB_0RA0RA_0RB1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LG_0RE1RD_0LE---_1LF0RB_0LA0LA_0LB1LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 3)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4042_07 : ~halts (TM_from_str "1RB0RE_1LC0RG_1LD1LC_1RA1LF_---1LF_0RF0LD_1LG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LG_1RD1RC_1LA1RF_---1RF_0LF0RD_1RG0LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4042_08 : ~halts (TM_from_str "1RB0RE_1LC1LE_0RA0LD_0LB0LF_1RA1RA_1LD0LG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RE_0LA0RD_0RB0RF_1LA1LA_1RD0RG_0RC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4042_09 : ~halts (TM_from_str "1RB0RE_1LC1LG_1LD0LB_1RD1LE_1LB0RF_1RA1LF_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RG_1RD0RB_1LD1RE_1RB0LF_1LA1RF_0RA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4042_10 : ~halts (TM_from_str "1RB0RE_1LC1RA_0LD1LC_0RA0LG_1RF1RB_0LB1LC_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LA_0RD1RC_0LA0RG_1LF1LB_0RB1RC_---0RA") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4042_11 : ~halts (TM_from_str "1RB0RE_1LC1RA_1LD0LC_1LA1LF_1RA1RE_0LG0LD_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LA_1RD0RC_1RA1RF_1LA1LE_0RG0RD_---1RC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4042_12 : ~halts (TM_from_str "1RB0RE_1LC1RG_1RB0LD_0RE0LC_0LF---_1RA1RB_0RF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LG_1LB0RD_0LE0RC_0RF---_1LA1LB_0LF0RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4042_13 : ~halts (TM_from_str "1RB0RE_1RC---_1LD0RE_1LE0LA_0LF1LE_1RG0LG_0RC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC---_1RD0LE_1RE0RA_0RF1RE_1LG0RG_0LC1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4042_14 : ~halts (TM_from_str "1RB0RE_1RC---_1LD0RF_1LF0LE_1RA0LF_1RG0LD_0LD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC---_1RD0LF_1RF0RE_1LA0RF_1LG0RD_0RD0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4042_15 : ~halts (TM_from_str "1RB0RE_1RC0LC_1RD1LA_1LE0RF_0LB1LE_0RG1RC_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0RC_1LD1RA_1RE0LF_0RB1RE_0LG1LC_1LE---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4042_16 : ~halts (TM_from_str "1RB0RE_1RC0LD_0LB0RF_0RF1LE_1LD0LE_---1RG_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0RD_0RB0LF_0LF1RE_1RD0RE_---1LG_0LA1LG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4042_17 : ~halts (TM_from_str "1RB0RE_1RC0LE_1RD0LD_1LA0RA_1LA1LF_0LB0LG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0RE_1LD0RD_1RA0LA_1RA1RF_0RB0RG_0RC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4042_18 : ~halts (TM_from_str "1RB0RE_1RC0RF_1RD1LG_1LE0LB_1LA0LF_1RA0LE_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0LF_1LD1RG_1RE0RB_1RA0RF_1LA0RE_---0RC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4042_19 : ~halts (TM_from_str "1RB0RE_1RC1LF_1LD1LF_---0LE_1RG0LF_1LE0LC_1RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1RF_1RD1RF_---0RE_1LG0RF_1RE0RC_1LA0LE") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4042_20 : ~halts (TM_from_str "1RB0RE_1RC1RA_0LD1LD_1RE0LC_1RG0LF_---1LC_1RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1LA_0RD1RD_1LE0RC_1LG0RF_---1RC_1LA1LD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4042_21 : ~halts (TM_from_str "1RB0RE_1RC1RE_1RD0RC_1LA1RG_1RA0LF_1LE0LE_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1LE_1LD0LC_1RA1LG_1LA0RF_1RE0RE_1LF---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4042_22 : ~halts (TM_from_str "1RB0RF_0LC---_---0RD_1LE0LA_0LF1LE_1RG0LG_1RD1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC---_---0LD_1RE0RA_0RF1RE_1LG0RG_1LD1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4042_23 : ~halts (TM_from_str "1RB0RF_0LC0LF_0RD1LB_1RE1RG_1LC1RF_0LB1RC_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC0RF_0LD1RB_1LE1LG_1RC1LF_0RB1LC_1LA---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4042_24 : ~halts (TM_from_str "1RB0RF_0LC0RA_---1LD_1RE1LB_1LA1LF_1LG0LE_0LD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC0LA_---1RD_1LE1RB_1RA1RF_1RG0RE_0RD0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
