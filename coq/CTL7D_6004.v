(* CTL7D_6004.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6004) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6004_00 : ~halts (TM_from_str "1RB1LG_1RC0RB_1LD1RD_1LF0LE_1RC0LC_1LE1LA_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0LB_1RD1LD_1RF0RE_1LC0RC_1RE1RA_0LB---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6004_01 : ~halts (TM_from_str "1RB1LG_1RC0RF_1LD1RD_0RB0LE_1LA1LC_0LA1RB_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0LF_1RD1LD_0LB0RE_1RA1RC_0RA1LB_---0LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6004_02 : ~halts (TM_from_str "1RB1LG_1RC1RF_1LD---_0LG0LE_0RF1LA_1RB1RG_0RB1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1LF_1RD---_0RG0RE_0LF1RA_1LB1LG_0LB1RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6004_03 : ~halts (TM_from_str "1RB1RA_0LC0RA_1LG1LD_1LE0LC_1LF1LC_0RE---_0RB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RC0LA_1RG1RD_1RE0RC_1RF1RC_0LE---_0LB0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6004_04 : ~halts (TM_from_str "1RB1RA_0LC1RE_0LD1LC_1LE0RD_0RA0LF_1RG1LF_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RC1LE_0RD1RC_1RE0LD_0LA0RF_1LG1RF_---0LB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6004_05 : ~halts (TM_from_str "1RB1RA_0RC0LB_1RD1RA_1RE0RE_1LF0RD_1LG0LD_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0RB_1LD1LA_1LE0LE_1RF0LD_1RG0RD_1RB---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6004_06 : ~halts (TM_from_str "1RB1RA_0RC0LE_0RD0RB_1RE0LA_1LF---_0RF1LG_0LD1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0RE_0LD0LB_1LE0RA_1RF---_0LF1RG_0RD1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6004_07 : ~halts (TM_from_str "1RB1RA_0RC1LB_0LD0RA_1LE1RE_1RA0LF_1LG0LE_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC1RB_0RD0LA_1RE1LE_1LA0RF_1RG0RE_0RD---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6004_08 : ~halts (TM_from_str "1RB1RA_0RC1LB_1RD0RA_1LE0LD_1RA0LF_1LE1LG_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC1RB_1LD0LA_1RE0RD_1LA0RF_1RE1RG_---1RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6004_09 : ~halts (TM_from_str "1RB1RA_1LC0LE_---0LD_1LE1RD_1RF1LG_0RA0RE_0RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0RE_---0RD_1RE1LD_1LF1RG_0LA0LE_0LA0RB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6004_10 : ~halts (TM_from_str "1RB1RA_1LC0LE_0LG0LD_1RE0LC_1LF0RB_---0RA_0RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0RE_0RG0RD_1LE0RC_1RF0LB_---0LA_0LA0RF") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6004_11 : ~halts (TM_from_str "1RB1RA_1LC0LE_1LD1LD_1RE1LG_0LG1LF_---0RA_1LB0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0RE_1RD1RD_1LE1RG_0RG1RF_---0LA_1RB0LB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6004_12 : ~halts (TM_from_str "1RB1RA_1LC0LF_0LE0LD_0RB0LC_0RA0LG_1LG1RF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0RF_0RE0RD_0LB0RC_0LA0RG_1RG1LF_---0LA") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6004_13 : ~halts (TM_from_str "1RB1RA_1LC0RA_0RA1LD_1LA1LE_0LG0LF_0RC0LD_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LA_0LA1RD_1RA1RE_0RG0RF_0LC0RD_0LA---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6004_14 : ~halts (TM_from_str "1RB1RA_1LC0RA_0RD0LC_1LE0LG_1LF0RB_1RB0LD_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LA_0LD0RC_1RE0RG_1RF0LB_1LB0RD_1LB---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6004_15 : ~halts (TM_from_str "1RB1RA_1LC0RB_1LE0LD_0RE1LE_0RA0LF_0LG1RF_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LB_1RE0RD_0LE1RE_0LA0RF_0RG1LF_---1RC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6004_16 : ~halts (TM_from_str "1RB1RA_1LC1LA_0RD0LD_0RA1LE_---0LF_0LG0LC_1RD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1RA_0LD0RD_0LA1RE_---0RF_0RG0RC_1LD0RC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6004_17 : ~halts (TM_from_str "1RB1RA_1LC1LF_0LE0LD_0RB0LC_0RF0LG_1RB0RA_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1RF_0RE0RD_0LB0RC_0LF0RG_1LB0LA_---0LC") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6004_18 : ~halts (TM_from_str "1RB1RA_1LC1RA_1RF0LD_0LE1LG_0LC0RC_0RA---_1LD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LA_1LF0RD_0RE1RG_0RC0LC_0LA---_1RD0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6004_19 : ~halts (TM_from_str "1RB1RA_1LC1RG_1LE0LD_0RB0LC_0RF1LG_---1RB_0LE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LG_1RE0RD_0LB0RC_0LF1RG_---1LB_0RE0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6004_20 : ~halts (TM_from_str "1RB1RA_1RC1LC_1RD1LE_1LC---_1LG0RF_1LD1RE_0RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC1RC_1LD1RE_1RC---_1RG0LF_1RD1LE_0LA0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6004_21 : ~halts (TM_from_str "1RB1RB_0RC0RB_1LD1RB_0LE---_0LF1LE_1LG0RA_0LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_0LC0LB_1RD1LB_0RE---_0RF1RE_1RG0LA_0RA0RD") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6004_22 : ~halts (TM_from_str "1RB1RB_0RC0RE_1LD0RB_0LD1RA_1LF0RG_0LE1LA_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_0LC0LE_1RD0LB_0RD1LA_1RF0LG_0RE1RA_0LC---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6004_23 : ~halts (TM_from_str "1RB1RB_1LC1RB_1RF1LD_1LA1LE_0LG0LC_0RB0RB_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC1LB_1LF1RD_1RA1RE_0RG0RC_0LB0LB_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6004_24 : ~halts (TM_from_str "1RB1RB_1RC0RB_1LD1RB_1LE1LC_0LG0LF_1RA1LA_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC0LB_1RD1LB_1RE1RC_0RG0RF_1LA1RA_0RC---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
