(* CTL7D_5179.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5179) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5179_00 : ~halts (TM_from_str "1RB0LA_1LC0RA_1RB1RD_---1RE_1LF0RC_0LA0LG_1RF1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LA_1LB1LD_---1LE_1RF0LC_0RA0RG_1LF1RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5179_01 : ~halts (TM_from_str "1RB0LA_1LC0RD_1LA1LC_1RF0RE_0RG0LC_1LA0RD_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LD_1RA1RC_1LF0LE_0LG0RC_1RA0LD_---1LC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5179_02 : ~halts (TM_from_str "1RB0LA_1LC0RD_1LA1LC_1RF0RE_0RG0LF_1LA0RD_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LD_1RA1RC_1LF0LE_0LG0RF_1RA0LD_---1LC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5179_03 : ~halts (TM_from_str "1RB0LA_1LC0RE_---1LD_1LA0RA_1RG0RF_0RC0LG_1LA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LE_---1RD_1RA0LA_1LG0LF_0LC0RG_1RA0LE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5179_04 : ~halts (TM_from_str "1RB0LA_1LC0RE_0LF0LD_1RA---_1LC0RG_1LF1LA_1RB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LE_0RF0RD_1LA---_1RC0LG_1RF1RA_1LB0LE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5179_05 : ~halts (TM_from_str "1RB0LA_1LC0RE_0LG0LD_1RE0LA_0RF0RB_---1LD_1LG1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LE_0RG0RD_1LE0RA_0LF0LB_---1RD_1RG1RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5179_06 : ~halts (TM_from_str "1RB0LA_1LC0RF_0LG0LD_1RE---_1RF0LA_0RG0RB_1LG1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LF_0RG0RD_1LE---_1LF0RA_0LG0LB_1RG1RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5179_07 : ~halts (TM_from_str "1RB0LA_1LC1LA_1LD1LC_1RE0LB_---0RF_1RB0RG_1RE1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1RA_1RD1RC_1LE0RB_---0LF_1LB0LG_1LE1RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5179_08 : ~halts (TM_from_str "1RB0LA_1LC1LA_1LD1LC_1RE0LB_---0RF_1RB0RG_1RE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1RA_1RD1RC_1LE0RB_---0LF_1LB0LG_1LE1RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5179_09 : ~halts (TM_from_str "1RB0LA_1LC1RD_1LA1LC_1LD0RE_0RG1RF_1LA1RD_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1LD_1RA1RC_1RD0LE_0LG1LF_1RA1LD_---1RD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5179_10 : ~halts (TM_from_str "1RB0LA_1RC0RA_1LD0LF_0LA0LE_1RD1LD_0RG1RF_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LA_1RD0RF_0RA0RE_1LD1RD_0LG1LF_1LB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5179_11 : ~halts (TM_from_str "1RB0LA_1RC0RA_1LD0RA_1LF0LE_0LA1LD_0RA0LG_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LA_1RD0LA_1RF0RE_0RA1RD_0LA0RG_1RD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5179_12 : ~halts (TM_from_str "1RB0LA_1RC0RA_1LD0RE_0LA0LE_1RF1LD_1RG0RA_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LA_1RD0LE_0RA0RE_1LF1RD_1LG0LA_---1RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5179_13 : ~halts (TM_from_str "1RB0LA_1RC0RA_1LD0RE_1RF0LE_1RG1LD_---1LA_1RF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LA_1RD0LE_1LF0RE_1LG1RD_---1RA_1LF0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5179_14 : ~halts (TM_from_str "1RB0LA_1RC0RA_1LD0RF_0LA1LE_1RA0RF_1RG0LC_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LA_1RD0LF_0RA1RE_1LA0LF_1LG0RC_---0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5179_15 : ~halts (TM_from_str "1RB0LA_1RC0RA_1LD0RF_0LF0LE_0LA1LD_1RB0RG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LA_1RD0LF_0RF0RE_0RA1RD_1LB0LG_0RD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5179_16 : ~halts (TM_from_str "1RB0LA_1RC0RA_1LD0RG_0LA0LE_0LF0RF_0LC0LA_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LA_1RD0LG_0RA0RE_0RF0LF_0RC0RA_1LB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5179_17 : ~halts (TM_from_str "1RB0LA_1RC0RA_1LD0RG_0LA0LE_1RD0RF_0LC---_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LA_1RD0LG_0RA0RE_1LD0LF_0RC---_1LB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5179_18 : ~halts (TM_from_str "1RB0LA_1RC0RA_1LD0RG_0LA0LE_1RD1RF_0LF1LD_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LA_1RD0LG_0RA0RE_1LD1LF_0RF1RD_1LB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5179_19 : ~halts (TM_from_str "1RB0LA_1RC0RA_1LD0RG_0RA0LE_1RF1LF_0LA0LE_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LA_1RD0LG_0LA0RE_1LF1RF_0RA0RE_0RD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5179_20 : ~halts (TM_from_str "1RB0LA_1RC0RA_1LD0RG_0RF0LE_0LA1LD_1LE0LD_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LA_1RD0LG_0LF0RE_0RA1RD_1RE0RD_1LB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5179_21 : ~halts (TM_from_str "1RB0LA_1RC0RA_1LD0RG_1LF0LE_1LF1LD_0RA0RD_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LA_1RD0LG_1RF0RE_1RF1RD_0LA0LD_1LB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5179_22 : ~halts (TM_from_str "1RB0LA_1RC0RA_1LD0RG_1RF0LE_1RD1LD_0LB1LA_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LA_1RD0LG_1LF0RE_1LD1RD_0RB1RA_0RD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5179_23 : ~halts (TM_from_str "1RB0LA_1RC0RA_1LD1RG_0LA0LE_1RD0LF_0RC1RC_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LA_1RD1LG_0RA0RE_1LD0RF_0LC1LC_0RB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5179_24 : ~halts (TM_from_str "1RB0LA_1RC0RA_1LD1RG_1LA0LE_0LA0LF_1RD1RC_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LA_1RD1LG_1RA0RE_0RA0RF_1LD1LC_0RB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
