(* CTL7D_4080.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4080) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4080_00 : ~halts (TM_from_str "1RB0LF_0LC1LC_0LB1RD_0RE1RG_1LF---_1LA0LA_1LG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC1RC_0RB1LD_0LE1LG_1RF---_1RA0RA_1RG0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4080_01 : ~halts (TM_from_str "1RB0LF_0LC1RC_---0RD_1RE0RG_1RF1RF_1LG0LC_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC1LC_---0LD_1LE0LG_1LF1LF_1RG0RC_1RA1RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4080_02 : ~halts (TM_from_str "1RB0LF_0RC---_1LD0LE_0LE1LE_1RG0RF_0RD0LG_1RC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC---_1RD0RE_0RE1RE_1LG0LF_0LD0RG_1LC1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4080_03 : ~halts (TM_from_str "1RB0LF_0RC---_1LD0RF_1RE1LA_1LG0LC_1RD0LD_1RD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC---_1RD0LF_1LE1RA_1RG0RC_1LD0RD_1LD1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4080_04 : ~halts (TM_from_str "1RB0LF_0RC0LA_1RD0RE_1LE1RG_0LA1LE_0LC0LB_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0RA_1LD0LE_1RE1LG_0RA1RE_0RC0RB_---1LC") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4080_05 : ~halts (TM_from_str "1RB0LF_0RC0LB_1RD0LA_1RE0RG_1LA0RA_0LA0LE_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0RB_1LD0RA_1LE0LG_1RA0LA_0RA0RE_1LB---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4080_06 : ~halts (TM_from_str "1RB0LF_0RC0LC_1LD0LA_1LE0RB_1RG1LB_---0RD_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0RC_1RD0RA_1RE0LB_1LG1RB_---0LD_---1LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4080_07 : ~halts (TM_from_str "1RB0LF_0RC0RA_1LD1LC_0LE0LG_0RF1LD_1LA0RD_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LA_1RD1RC_0RE0RG_0LF1RD_1RA0LD_1LE---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4080_08 : ~halts (TM_from_str "1RB0LF_0RC0RB_1LD0RA_1LE1LC_1RC1RB_1LF1LG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LB_1RD0LA_1RE1RC_1LC1LB_1RF1RG_0RD---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4080_09 : ~halts (TM_from_str "1RB0LF_0RC0RD_1LA0LA_1LE0RE_0LF0RG_1RA0LA_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LD_1RA0RA_1RE0LE_0RF0LG_1LA0RA_0RE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4080_10 : ~halts (TM_from_str "1RB0LF_0RC0RG_0LC1RD_0RE0RG_1LF---_1LA0LA_1RD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LG_0RC1LD_0LE0LG_1RF---_1RA0RA_1LD0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4080_11 : ~halts (TM_from_str "1RB0LF_0RC0RG_1LD---_1LE0LF_1RA0LF_1LA0LA_1RB0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LG_1RD---_1RE0RF_1LA0RF_1RA0RA_1LB0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4080_12 : ~halts (TM_from_str "1RB0LF_0RC0RG_1LD---_1LE0LF_1RE0LF_1LA0LA_1RB0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LG_1RD---_1RE0RF_1LE0RF_1RA0RA_1LB0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4080_13 : ~halts (TM_from_str "1RB0LF_0RC0RG_1RD1LG_1LE---_1LA1LE_0LC0LC_1RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LG_1LD1RG_1RE---_1RA1RE_0RC0RC_1LA0LE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4080_14 : ~halts (TM_from_str "1RB0LF_0RC1LA_0LD0RD_1LE0RF_0RG1LA_1RE0LB_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1RA_0RD0LD_1RE0LF_0LG1RA_1LE0RB_---1LB") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4080_15 : ~halts (TM_from_str "1RB0LF_0RC1LC_0LD1RD_0RE0RG_1LF---_1LA0LA_1RD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1RC_0RD1LD_0LE0LG_1RF---_1RA0RA_1LD0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4080_16 : ~halts (TM_from_str "1RB0LF_0RC1RA_1LD1RG_0LE1LA_1RB1LE_---0LD_1LC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LA_1RD1LG_0RE1RA_1LB1RE_---0RD_1RC0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4080_17 : ~halts (TM_from_str "1RB0LF_0RC1RB_1RD0RG_1LE---_1LA1LF_1RA1LE_1RB1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LB_1LD0LG_1RE---_1RA1RF_1LA1RE_1LB1LF") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4080_18 : ~halts (TM_from_str "1RB0LF_0RC1RD_0LD---_0RE0RG_1LF1RA_0LG0RF_1LA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LD_0RD---_0LE0LG_1RF1LA_0RG0LF_1RA0LE") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4080_19 : ~halts (TM_from_str "1RB0LF_0RC1RE_1RD1RG_1LE0RF_1RF1LF_1RA0LE_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LE_1LD1LG_1RE0LF_1LF1RF_1LA0RE_1RD---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4080_20 : ~halts (TM_from_str "1RB0LF_0RC1RG_1LD0LE_0LC---_1RF1LE_1RA1LG_1RD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LG_1RD0RE_0RC---_1LF1RE_1LA1RG_1LD0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4080_21 : ~halts (TM_from_str "1RB0LF_1LC0LC_1LE1LD_0LC0LG_1RF---_0RA0RG_1RF0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0RC_1RE1RD_0RC0RG_1LF---_0LA0LG_1LF0LD") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4080_22 : ~halts (TM_from_str "1RB0LF_1LC0LE_1RB0LD_1LC1LE_0RA1RF_1RE1RG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0RE_1LB0RD_1RC1RE_0LA1LF_1LE1LG_0RC---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4080_23 : ~halts (TM_from_str "1RB0LF_1LC0RB_0RF0LD_1LE---_0LC0LG_1LG1RB_1LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LB_0LF0RD_1RE---_0RC0RG_1RG1LB_1RA0RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4080_24 : ~halts (TM_from_str "1RB0LF_1LC0RD_0RB1LA_1LE0RC_1LE1RA_1RB0LG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LD_0LB1RA_1RE0LC_1RE1LA_1LB0RG_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
