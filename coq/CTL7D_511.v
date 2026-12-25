(* CTL7D_511.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 511) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_511_00 : ~halts (TM_from_str "1RB0LG_1RC1RD_0LD1LC_1RE0LC_0RF---_0RA1RF_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LD_0RD1RC_1LE0RC_0LF---_0LA1LF_0RD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_511_01 : ~halts (TM_from_str "1RB0LG_1RC1RD_0LD1RE_1LD1LC_---0RF_1LG1RB_1LA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LD_0RD1LE_1RD1RC_---0LF_1RG1LB_1RA0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_511_02 : ~halts (TM_from_str "1RB0LG_1RC1RD_0RD0LE_0RE1LA_1LE0LF_1RA0LF_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LD_0LD0RE_0LE1RA_1RE0RF_1LA0RF_---1RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_511_03 : ~halts (TM_from_str "1RB0LG_1RC1RD_0RD0LF_0RE1LA_1LE0LF_1RA0LF_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LD_0LD0RF_0LE1RA_1RE0RF_1LA0RF_---1RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_511_04 : ~halts (TM_from_str "1RB0LG_1RC1RD_0RD1LA_1LE1RB_1LF0LF_1LC0LB_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LD_0LD1RA_1RE1LB_1RF0RF_1RC0RB_---0LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_511_05 : ~halts (TM_from_str "1RB0LG_1RC1RD_0RD1RC_1LE0RA_1LF---_0LG0LF_1LC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LD_0LD1LC_1RE0LA_1RF---_0RG0RF_1RC1RB") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_511_06 : ~halts (TM_from_str "1RB0LG_1RC1RD_1LB0RB_1LE1LC_1LF1LD_0LA0RE_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LD_1RB0LB_1RE1RC_1RF1RD_0RA0LE_---1RD") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_511_07 : ~halts (TM_from_str "1RB0LG_1RC1RD_1LD0RE_1LF0LC_1RB1LC_0LA0RE_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LD_1RD0LE_1RF0RC_1LB1RC_0RA0LE_1RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_511_08 : ~halts (TM_from_str "1RB0LG_1RC1RD_1LD0RE_1LF0LC_1RB1LC_0LA1RE_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LD_1RD0LE_1RF0RC_1LB1RC_0RA1LE_1RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_511_09 : ~halts (TM_from_str "1RB0LG_1RC1RD_1LD0RF_1LE0LD_0LA0LC_1RC0RB_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LD_1RD0LF_1RE0RD_0RA0RC_1LC0LB_0RB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_511_10 : ~halts (TM_from_str "1RB0LG_1RC1RD_1RD0RG_1LE0RF_---0LB_0LF1LA_0RB1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LD_1LD0LG_1RE0LF_---0RB_0RF1RA_0LB1RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_511_11 : ~halts (TM_from_str "1RB0LG_1RC1RE_0LD---_1LA1LB_1LD0RF_1LD1RB_1LA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LE_0RD---_1RA1RB_1RD0LF_1RD1LB_1RA0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_511_12 : ~halts (TM_from_str "1RB0LG_1RC1RE_0RD---_1LA1LF_1LD0RA_1RA1LG_0RF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LE_0LD---_1RA1RF_1RD0LA_1LA1RG_0LF0RA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_511_13 : ~halts (TM_from_str "1RB0LG_1RC1RE_1LC1RD_---0LE_1LE0RF_1LG1RB_1LA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LE_1RC1LD_---0RE_1RE0LF_1RG1LB_1RA0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_511_14 : ~halts (TM_from_str "1RB0LG_1RC1RE_1LD0RA_0LD0LE_1RA0LF_1LB1RC_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LE_1RD0LA_0RD0RE_1LA0RF_1RB1LC_---0LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_511_15 : ~halts (TM_from_str "1RB0LG_1RC1RF_0LD0RE_1LA0LE_1LD0RB_0LA0RB_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LF_0RD0LE_1RA0RE_1RD0LB_0RA0LB_1LE---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_511_16 : ~halts (TM_from_str "1RB0LG_1RC1RF_0RD0LE_1RE0RA_1LB0RF_1RA1LF_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LF_0LD0RE_1LE0LA_1RB0LF_1LA1RF_---0RF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_511_17 : ~halts (TM_from_str "1RB0LG_1RC1RF_0RD1LA_0RE---_1LA0RA_1LC0LG_0LB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LF_0LD1RA_0LE---_1RA0LA_1RC0RG_0RB1RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_511_18 : ~halts (TM_from_str "1RB0LG_1RC1RF_1LD---_0LA0RE_1LG1RF_1LG0RB_0LD1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LF_1RD---_0RA0LE_1RG1LF_1RG0LB_0RD1RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_511_19 : ~halts (TM_from_str "1RB0LG_1RC1RF_1LD---_0LE0LD_1RF0RA_1RE1RA_1LD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LF_1RD---_0RE0RD_1LF0LA_1LE1LA_1RD1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_511_20 : ~halts (TM_from_str "1RB0LG_1RC1RF_1LD0LB_0LE0LD_1RE1LC_0LF1RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LF_1RD0RB_0RE0RD_1LE1RC_0RF1LG_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_511_21 : ~halts (TM_from_str "1RB0LG_1RC1RF_1LD0LE_0LA0LC_1LC0RA_1LE0RB_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LF_1RD0RE_0RA0RC_1RC0LA_1RE0LB_0LB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_511_22 : ~halts (TM_from_str "1RB0LG_1RC1RF_1LD0RA_1LF0LE_---0LC_1RB0LB_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LF_1RD0LA_1RF0RE_---0RC_1LB0RB_1RA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_511_23 : ~halts (TM_from_str "1RB0LG_1RC1RF_1LD0RE_0RB0LE_1LC0LE_0RD1LA_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LF_1RD0LE_0LB0RE_1RC0RE_0LD1RA_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_511_24 : ~halts (TM_from_str "1RB0LG_1RC1RF_1LD1RA_0LE0LD_1LA1LE_0RB0LC_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LF_1RD1LA_0RE0RD_1RA1RE_0LB0RC_---1LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
