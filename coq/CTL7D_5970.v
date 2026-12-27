(* CTL7D_5970.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5970) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5970_00 : ~halts (TM_from_str "1RB1RA_0RC---_1LD0RE_1LC0LF_0RD0LA_0LG0LA_1RA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC---_1RD0LE_1RC0RF_0LD0RA_0RG0RA_1LA1RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5970_01 : ~halts (TM_from_str "1RB1RA_1LC0LE_0LB1LD_0RA1RB_1RE1RF_0RG---_1LB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0RE_0RB1RD_0LA1LB_1LE1LF_0LG---_1RB0LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5970_02 : ~halts (TM_from_str "1RB1RA_1LC0LE_0LF0LD_0RE0LC_1LF0RB_0RA0LG_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0RE_0RF0RD_0LE0RC_1RF0LB_0LA0RG_---0LC") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5970_03 : ~halts (TM_from_str "1RB1RA_1LC0LE_1LE0LD_0RB1LC_1RF1RD_0RG1LF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0RE_1RE0RD_0LB1RC_1LF1LD_0LG1RF_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5970_04 : ~halts (TM_from_str "1RB1RA_1LC0RA_1LF0LD_0LE0LC_0RB1RF_0RB1LG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LA_1RF0RD_0RE0RC_0LB1LF_0LB1RG_---0LA") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5970_05 : ~halts (TM_from_str "1RB1RA_1LC0RB_1LE0LD_0RD1LE_0RA0LF_0LG1RF_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LB_1RE0RD_0LD1RE_0LA0RF_0RG1LF_---1RC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5970_06 : ~halts (TM_from_str "1RB1RA_1LC0RD_0RA0LD_0RB1RE_1LF---_1RE0LG_0RB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LD_0LA0RD_0LB1LE_1RF---_1LE0RG_0LB0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5970_07 : ~halts (TM_from_str "1RB1RA_1LC0RF_1LD0LC_1LE0LF_0LF0LD_0RG0RC_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LF_1RD0RC_1RE0RF_0RF0RD_0LG0LC_0LA---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5970_08 : ~halts (TM_from_str "1RB1RA_1LC0RG_0RA1LD_0RE1LE_1RA0LF_1RC0LD_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LG_0LA1RD_0LE1RE_1LA0RF_1LC0RD_1LF---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5970_09 : ~halts (TM_from_str "1RB1RA_1LC1LA_1RE0LD_0RE1LF_0RA---_1LG0LC_0RB1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1RA_1LE0RD_0LE1RF_0LA---_1RG0RC_0LB1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5970_10 : ~halts (TM_from_str "1RB1RA_1LC1LE_0LF0LD_0RE0LC_1LF0RB_0RA1LG_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1RE_0RF0RD_0LE0RC_1RF0LB_0LA1RG_---0LE") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5970_11 : ~halts (TM_from_str "1RB1RA_1LC1LF_0LE0LD_0RB0LC_0RA0LG_0LE0RA_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1RF_0RE0RD_0LB0RC_0LA0RG_0RE0LA_---0LF") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5970_12 : ~halts (TM_from_str "1RB1RA_1LC1LF_0LE0LD_0RB0LC_0RF0LF_0LG0RA_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1RF_0RE0RD_0LB0RC_0LF0RF_0RG0LA_0LA---") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5970_13 : ~halts (TM_from_str "1RB1RA_1LC1LF_0LE0LD_0RB0LC_1RF0LG_0LF0RA_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1RF_0RE0RD_0LB0RC_1LF0RG_0RF0LA_---0LA") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5970_14 : ~halts (TM_from_str "1RB1RA_1LC1LG_0LE0LD_0RB0LC_1RF0LG_0LG---_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1RG_0RE0RD_0LB0RC_1LF0RG_0RG---_---0LA") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5970_15 : ~halts (TM_from_str "1RB1RA_1RC0RF_1LC1RD_0RB1LE_1LD1LF_1RG0LE_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LF_1RC1LD_0LB1RE_1RD1RF_1LG0RE_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5970_16 : ~halts (TM_from_str "1RB1RB_1LC0RC_1RD1LD_1LE0LD_0RF1RA_---0RG_1RB1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC0LC_1LD1RD_1RE0RD_0LF1LA_---0LG_1LB1LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5970_17 : ~halts (TM_from_str "1RB1RB_1LC0RF_1LD0RD_1LE0LC_1RA0LB_0RE1RG_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC0LF_1RD0LD_1RE0RC_1LA0RB_0LE1LG_0LF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5970_18 : ~halts (TM_from_str "1RB1RB_1RC0LF_1LD0RA_---0LE_0RE1LB_1RC1LG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC0RF_1RD0LA_---0RE_0LE1RB_1LC1RG_0RD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5970_19 : ~halts (TM_from_str "1RB1RB_1RC0LF_1LD0RA_0LE0LE_0RE1LB_0RC1LG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC0RF_1RD0LA_0RE0RE_0LE1RB_0LC1RG_0RD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5970_20 : ~halts (TM_from_str "1RB1RB_1RC1LG_1LD1RE_0RD0LC_1RF---_0RB0RF_1LA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC1RG_1RD1LE_0LD0RC_1LF---_0LB0LF_1RA1RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5970_21 : ~halts (TM_from_str "1RB1RC_0LA0LE_1RD0RA_1LE0LA_1LG1LF_1RG1LB_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RA0RE_1LD0LA_1RE0RA_1RG1RF_1LG1RB_---0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5970_22 : ~halts (TM_from_str "1RB1RC_0LA1LC_1LD1RD_0RF1LE_0LD0LC_0RG1RA_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RA1RC_1RD1LD_0LF1RE_0RD0RC_0LG1LA_---0LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5970_23 : ~halts (TM_from_str "1RB1RC_0LA1RB_1LD0RC_1RB1LE_0RA0LF_---1LG_1LB1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RA1LB_1RD0LC_1LB1RE_0LA0RF_---1RG_1RB1RD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5970_24 : ~halts (TM_from_str "1RB1RC_0RC---_1RD1RE_1LC0LG_1RA1LF_0LG0LD_0RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC---_1LD1LE_1RC0RG_1LA1RF_0RG0RD_0LB0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
