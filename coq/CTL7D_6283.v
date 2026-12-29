(* CTL7D_6283.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6283) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6283_00 : ~halts (TM_from_str "1RB1LD_1LC1LA_0LF1RA_---0RE_0RB1RE_0LA0LG_0RE0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1RA_0RF1LA_---0LE_0LB1LE_0RA0RG_0LE0RF") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6283_01 : ~halts (TM_from_str "1RB1LE_0LC1RA_---1LD_0RA1RG_1LF1LB_1RG0LF_1LA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC1LA_---1RD_0LA1LG_1RF1RB_1LG0RF_1RA0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6283_02 : ~halts (TM_from_str "1RB1LE_0LC1RG_0LD1LD_1RA1LC_---1LF_0RB0LA_0RC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC1LG_0RD1RD_1LA1RC_---1RF_0LB0RA_0LC0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6283_03 : ~halts (TM_from_str "1RB1LE_1RC---_1LD1RD_0LD1RA_0RF0RE_0RC0LG_1LG1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC---_1RD1LD_0RD1LA_0LF0LE_0LC0RG_1RG1RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6283_04 : ~halts (TM_from_str "1RB1LE_1RC1LA_1LD1LF_0LD1RA_0RC0RE_1LB1LG_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1RA_1RD1RF_0RD1LA_0LC0LE_1RB1RG_1LB---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6283_05 : ~halts (TM_from_str "1RB1LE_1RC1LF_1LD---_1LD0RA_0LE1RA_0RG0RF_1RD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1RF_1RD---_1RD0LA_0RE1LA_0LG0LF_1LD0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6283_06 : ~halts (TM_from_str "1RB1LF_0RC1LE_1LB1RD_1RE1RC_1LA0RF_---1LG_0LB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1RE_1RB1LD_1LE1LC_1RA0LF_---1RG_0RB0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6283_07 : ~halts (TM_from_str "1RB1LF_1LC0RB_1LD1LA_0LC1RE_1RF1LF_---0LG_1RE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LB_1RD1RA_0RC1LE_1LF1RF_---0RG_1LE0LA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6283_08 : ~halts (TM_from_str "1RB1LF_1RC0LE_1RD1RE_1LD1LE_1LA0RC_0LB0LG_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0RE_1LD1LE_1RD1RE_1RA0LC_0RB0RG_0LF---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6283_09 : ~halts (TM_from_str "1RB1LF_1RC1LC_0RD0LA_0LE0RB_1RF0RC_1LF0LG_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1RC_0LD0RA_0RE0LB_1LF0LC_1RF0RG_---1RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6283_10 : ~halts (TM_from_str "1RB1LG_0RC---_0RD1LF_1LE1LA_0LE1RA_1RD0RG_0RC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC---_0LD1RF_1RE1RA_0RE1LA_1LD0LG_0LC0LF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6283_11 : ~halts (TM_from_str "1RB1LG_1LC1RB_0RA1LD_0LC0RE_---1RF_1LB0RB_0LA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LB_0LA1RD_0RC0LE_---1LF_1RB0LB_0RA1RE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6283_12 : ~halts (TM_from_str "1RB1RA_0LC0RE_1LA1LD_1LC0LC_1LG0RF_---1LA_1LG1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RC0LE_1RA1RD_1RC0RC_1RG0LF_---1RA_1RG1RC") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6283_13 : ~halts (TM_from_str "1RB1RA_1LC1LG_0LE0LD_0RB0LC_1RF0LF_0LG1RF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1RG_0RE0RD_0LB0RC_1LF0RF_0RG1LF_---0LA") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6283_14 : ~halts (TM_from_str "1RB1RA_1RC0RB_0RD0LG_0LE1RE_1RF---_1LG0LA_1LG1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LB_0LD0RG_0RE1LE_1LF---_1RG0RA_1RG1RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6283_15 : ~halts (TM_from_str "1RB1RA_1RC0RB_1RD0LG_1LE1LD_---1LF_1LG0LA_0RG1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LB_1LD0RG_1RE1RD_---1RF_1RG0RA_0LG1RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6283_16 : ~halts (TM_from_str "1RB1RB_1RC1RA_1LD1LC_0RE0LD_1RF1RF_1LA0RG_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC1LA_1RD1RC_0LE0RD_1LF1LF_1RA0LG_---1LE") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6283_17 : ~halts (TM_from_str "1RB1RC_0RC0LE_1RD0RC_1LE0LF_1LG1LA_---0RG_1LD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC0RE_1LD0LC_1RE0RF_1RG1RA_---0LG_1RD1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6283_18 : ~halts (TM_from_str "1RB1RC_1LC0RC_0RD0RA_1LE1RD_1LF1LG_---0LB_0LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LC_0LD0LA_1RE1LD_1RF1RG_---0RB_0RA0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6283_19 : ~halts (TM_from_str "1RB1RC_1LC0RG_0RF0LD_0LE0LC_1RA1LD_0RG---_1RB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LG_0LF0RD_0RE0RC_1LA1RD_0LG---_1LB1LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6283_20 : ~halts (TM_from_str "1RB1RC_1RC0LD_1LD1RE_1LC1LA_1RG1LF_0RB0RF_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0RD_1RD1LE_1RC1RA_1LG1RF_0LB0LF_0LD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6283_21 : ~halts (TM_from_str "1RB1RD_1LC---_0LC1RA_1LD0RE_1RD0RF_0RG0LE_0RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC---_0RC1LA_1RD0LE_1LD0LF_0LG0RE_0LB0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6283_22 : ~halts (TM_from_str "1RB1RD_1LC---_1LF1RA_0LE1RC_0LD1RF_0RG0RF_1LD1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC---_1RF1LA_0RE1LC_0RD1LF_0LG0LF_1RD1RB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6283_23 : ~halts (TM_from_str "1RB1RD_1LC0RD_1LE1RB_1LB0RB_1LF0LA_0LG0RA_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LD_1RE1LB_1RB0LB_1RF0RA_0RG0LA_0RC---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6283_24 : ~halts (TM_from_str "1RB1RD_1LC0RG_1LB0LD_1LE0RC_0RF1LF_---1LA_1LA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LG_1RB0RD_1RE0LC_0LF1RF_---1RA_1RA1LG") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
