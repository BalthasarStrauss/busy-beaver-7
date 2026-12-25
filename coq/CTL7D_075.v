(* CTL7D_075.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 75) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_075_00 : ~halts (TM_from_str "1RB0LF_1LC1RG_---0LD_1LE0LE_1LF1LC_0RG1LG_1LA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LG_---0RD_1RE0RE_1RF1RC_0LG1RG_1RA0LA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_075_01 : ~halts (TM_from_str "1RB0LF_1RC---_0LD0RE_0LA1LD_1RG0RD_1LE1LF_1RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC---_0RD0LE_0RA1RD_1LG0LD_1RE1RF_1LA0LE") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_075_02 : ~halts (TM_from_str "1RB0LF_1RC---_0LD1RG_1LE1LD_0RA0LF_1RE0LD_0RC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC---_0RD1LG_1RE1RD_0LA0RF_1LE0RD_0LC1LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_075_03 : ~halts (TM_from_str "1RB0LF_1RC---_0RD0RA_1LE1RE_0LF1RD_0LG0LD_1RG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC---_0LD0LA_1RE1LE_0RF1LD_0RG0RD_1LG0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_075_04 : ~halts (TM_from_str "1RB0LF_1RC---_0RD0RA_1LE1RE_0LF1RE_0LG0LD_1RG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC---_0LD0LA_1RE1LE_0RF1LE_0RG0RD_1LG0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_075_05 : ~halts (TM_from_str "1RB0LF_1RC---_0RD1RG_1LE1RC_0LA0LE_1LE0RB_1RC1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC---_0LD1LG_1RE1LC_0RA0RE_1RE0LB_1LC1LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_075_06 : ~halts (TM_from_str "1RB0LF_1RC---_1LD0RE_0LG1LE_0RC0LA_1RD1LF_1LC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC---_1RD0LE_0RG1RE_0LC0RA_1LD1RF_1RC1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_075_07 : ~halts (TM_from_str "1RB0LF_1RC---_1LD1RE_0LA0LC_1LA0LF_0LC0RG_1RF0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC---_1RD1LE_0RA0RC_1RA0RF_0RC0LG_1LF0LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_075_08 : ~halts (TM_from_str "1RB0LF_1RC---_1RD0RE_1LE0LF_0RA0LA_1RA0LG_1RC1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC---_1LD0LE_1RE0RF_0LA0RA_1LA0RG_1LC1RC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_075_09 : ~halts (TM_from_str "1RB0LF_1RC0LA_0RD0RB_1LE0RD_1RE1LF_---0LG_1LB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0RA_0LD0LB_1RE0LD_1LE1RF_---0RG_1RB1RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_075_10 : ~halts (TM_from_str "1RB0LF_1RC0LA_0RD1LG_1LE1RB_0LB1LA_0LE0RC_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0RA_0LD1RG_1RE1LB_0RB1RA_0RE0LC_---0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_075_11 : ~halts (TM_from_str "1RB0LF_1RC0LA_0RD1RG_1RE1LD_1LF0RF_0LA1LA_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0RA_0LD1LG_1LE1RD_1RF0LF_0RA1RA_0LD---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_075_12 : ~halts (TM_from_str "1RB0LF_1RC0LA_1RD0RA_1RE0LB_0LF---_1RG1LF_1LB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0RA_1LD0LA_1LE0RB_0RF---_1LG1RF_1RB0LA") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_075_13 : ~halts (TM_from_str "1RB0LF_1RC0LD_0RD0LB_1LE1RG_0LF---_0LB0LA_1LC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0RD_0LD0RB_1RE1LG_0RF---_0RB0RA_1RC1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_075_14 : ~halts (TM_from_str "1RB0LF_1RC0LE_0RD---_1RE0RA_1LF1RD_0LB1LG_0LF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0RE_0LD---_1LE0LA_1RF1LD_0RB1RG_0RF0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_075_15 : ~halts (TM_from_str "1RB0LF_1RC0LE_1RD0RA_1LE1LD_---1RA_1LA1LG_1RE1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0RE_1LD0LA_1RE1RD_---1LA_1RA1RG_1LE1RA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_075_16 : ~halts (TM_from_str "1RB0LF_1RC0LF_1LD1RA_0LG1LE_1LF0LA_1RD0RB_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0RF_1RD1LA_0RG1RE_1RF0RA_1LD0LB_---1RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_075_17 : ~halts (TM_from_str "1RB0LF_1RC0LG_0LD1RB_0RB1LE_---0LA_1RB1LB_1LF1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0RG_0RD1LB_0LB1RE_---0RA_1LB1RB_1RF1LD") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_075_18 : ~halts (TM_from_str "1RB0LF_1RC0LG_0RD0RB_1RE1LB_1LA0LB_1LC1RE_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0RG_0LD0LB_1LE1RB_1RA0RB_1RC1LE_0RD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_075_19 : ~halts (TM_from_str "1RB0LF_1RC0LG_1RD0RB_1LE0LA_---1LD_0RB0LB_0RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0RG_1LD0LB_1RE0RA_---1RD_0LB0RB_0LA0RD") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_075_20 : ~halts (TM_from_str "1RB0LF_1RC0RA_0LD0RB_---1RE_1LA0LC_0LG0LE_0RA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_0RD0LB_---1LE_1RA0RC_0RG0RE_0LA1RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_075_21 : ~halts (TM_from_str "1RB0LF_1RC0RA_0RD0RE_0LE---_0RF1RB_1LG1LD_1LB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_0LD0LE_0RE---_0LF1LB_1RG1RD_1RB0RC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_075_22 : ~halts (TM_from_str "1RB0LF_1RC0RA_0RD0RE_0LE---_0RF1RB_1LG1LF_1LB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_0LD0LE_0RE---_0LF1LB_1RG1RF_1RB0RC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_075_23 : ~halts (TM_from_str "1RB0LF_1RC0RA_0RD0RG_1LE---_1LB0LC_1LE1RD_1RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_0LD0LG_1RE---_1RB0RC_1RE1LD_1LA1LB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_075_24 : ~halts (TM_from_str "1RB0LF_1RC0RA_1LD0LG_---0LE_1LA1LE_1RA0LD_1RC0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_1RD0RG_---0RE_1RA1RE_1LA0RD_1LC0LG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
