(* CTL7D_3522.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3522) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3522_00 : ~halts (TM_from_str "1RB1RF_1LC0RE_1LD1LB_1LA0LG_0RF1RB_0RA0LB_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LE_1RD1RB_1RA0RG_0LF1LB_0LA0RB_1RD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3522_01 : ~halts (TM_from_str "1RB1RF_1LC1RA_0LD0LC_1LE1LD_1LA0LE_0RG0LB_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LA_0RD0RC_1RE1RD_1RA0RE_0LG0RB_0LE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3522_02 : ~halts (TM_from_str "1RB1RF_1LC1RE_1LA1LD_1LC0LC_1LA0RF_0RG1RB_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LE_1RA1RD_1RC0RC_1RA0LF_0LG1LB_---0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3522_03 : ~halts (TM_from_str "1RB1RF_1LC1RF_0LD0LC_1RD1LE_0LG1RA_0RB0LE_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LF_0RD0RC_1LD1RE_0RG1LA_0LB0RE_---0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3522_04 : ~halts (TM_from_str "1RB1RF_1LC1RG_0LD0LC_0RE1LD_1RF1LB_0RA1RA_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LG_0RD0RC_0LE1RD_1LF1RB_0LA1LA_1LA---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3522_05 : ~halts (TM_from_str "1RB1RF_1RC---_1RD0RC_1LE0RB_0LA0RA_1LG0RD_0LG0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC---_1LD0LC_1RE0LB_0RA0LA_1RG0LD_0RG0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3522_06 : ~halts (TM_from_str "1RB1RF_1RC0LA_1LD0LE_1RA0LC_1LC1LC_0RD0RG_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RA_1RD0RE_1LA0RC_1RC1RC_0LD0LG_1RA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3522_07 : ~halts (TM_from_str "1RB1RF_1RC0RC_1LD0RC_0LF1LE_1LA0LA_0RG0LD_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0LC_1RD0LC_0RF1RE_1RA0RA_0LG0RD_1LC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3522_08 : ~halts (TM_from_str "1RB1RF_1RC1LB_1LD0LA_1LF0LE_---1LA_0RG0LC_0LD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1RB_1RD0RA_1RF0RE_---1RA_0LG0RC_0RD1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3522_09 : ~halts (TM_from_str "1RB1RF_1RC1LD_1LB1RA_1LE0LB_1LC0RA_1RG0RC_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1RD_1RB1LA_1RE0RB_1RC0LA_1LG0LC_---1LC") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3522_10 : ~halts (TM_from_str "1RB1RF_1RC1LE_1RD---_0LE1LG_1LF0RD_1RG0LB_0RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1RE_1LD---_0RE1RG_1RF0LD_1LG0RB_0LA0RD") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3522_11 : ~halts (TM_from_str "1RB1RF_1RC1RD_1LD0LF_1LB0LE_1RA1LC_0LD0RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1LD_1RD0RF_1RB0RE_1LA1RC_0RD0LG_0LA---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3522_12 : ~halts (TM_from_str "1RB1RF_1RC1RG_1LD0LC_1LE1LD_1RA0LE_---1RG_1LF0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1LG_1RD0RC_1RE1RD_1LA0RE_---1LG_1RF0LE") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3522_13 : ~halts (TM_from_str "1RB1RG_0LC0RE_1RC1LD_1LE0LC_0RF0LD_1LG1RA_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC0LE_1LC1RD_1RE0RC_0LF0RD_1RG1LA_1RB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3522_14 : ~halts (TM_from_str "1RB1RG_0LC1LA_1RD1LB_0RE0RF_1RF1RD_1RA0RA_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC1RA_1LD1RB_0LE0LF_1LF1LD_1LA0LA_---1RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3522_15 : ~halts (TM_from_str "1RB1RG_0LC1LG_0LD1LB_1RE0LE_0LF1RA_---1RD_1LB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC1RG_0RD1RB_1LE0RE_0RF1LA_---1LD_1RB0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3522_16 : ~halts (TM_from_str "1RB1RG_0LC1RF_1RB1LD_1LE0LC_1RF0LD_1RA0RE_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC1LF_1LB1RD_1RE0RC_1LF0RD_1LA0LE_0LE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3522_17 : ~halts (TM_from_str "1RB1RG_0RC---_0RD0LA_1RE1RA_0LF1LE_0RB1LD_1LF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC---_0LD0RA_1LE1LA_0RF1RE_0LB1RD_1RF0RC") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3522_18 : ~halts (TM_from_str "1RB1RG_0RC0RD_1LA0LE_1RE0RF_1LC0RB_0LF1RA_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0LD_1RA0RE_1LE0LF_1RC0LB_0RF1LA_---0RC") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3522_19 : ~halts (TM_from_str "1RB1RG_0RC0RE_1LC0LD_1RB1LD_1RF0LC_---1RA_0LC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0LE_1RC0RD_1LB1RD_1LF0RC_---1LA_0RC1LG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3522_20 : ~halts (TM_from_str "1RB1RG_1LC---_0LD0LC_1RE1LF_1RD0RA_1LC1RE_0RF1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC---_0RD0RC_1LE1RF_1LD0LA_1RC1LE_0LF1LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3522_21 : ~halts (TM_from_str "1RB1RG_1LC---_1LE1LD_1LE0LA_1RF0LC_0RA1RD_0RF0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC---_1RE1RD_1RE0RA_1LF0RC_0LA1LD_0LF0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3522_22 : ~halts (TM_from_str "1RB1RG_1LC0LF_0RC1LD_1RE1LB_---0RF_0LD1RA_1LB1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RF_0LC1RD_1LE1RB_---0LF_0RD1LA_1RB1RE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3522_23 : ~halts (TM_from_str "1RB1RG_1LC0RA_0LA1LD_0RE---_1LF1RE_0LB0LG_0LE0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LA_0RA1RD_0LE---_1RF1LE_0RB0RG_0RE0LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3522_24 : ~halts (TM_from_str "1RB1RG_1LC0RB_1LB1LD_0RE1RA_1RD0LF_0LE0RA_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LB_1RB1RD_0LE1LA_1LD0RF_0RE0LA_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
