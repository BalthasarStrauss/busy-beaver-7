(* CTL7D_3855.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3855) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3855_00 : ~halts (TM_from_str "1RB0LD_0RC1LB_1LD1RE_1LA0LA_0RG0RF_1RB0LF_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1RB_1RD1LE_1RA0RA_0LG0LF_1LB0RF_0RF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3855_01 : ~halts (TM_from_str "1RB0LD_0RC1LE_1RD0LA_1LE0RB_0LF0LD_1LG0RE_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1RE_1LD0RA_1RE0LB_0RF0RD_1RG0LE_0RA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3855_02 : ~halts (TM_from_str "1RB0LD_0RC1LF_1LD1RD_0RE1LG_1LA1LB_0LA1LF_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1RF_1RD1LD_0LE1RG_1RA1RB_0RA1RF_---0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3855_03 : ~halts (TM_from_str "1RB0LD_0RC1LF_1RD1RD_0RE1LG_1LA0LB_1RD1LF_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1RF_1LD1LD_0LE1RG_1RA0RB_1LD1RF_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3855_04 : ~halts (TM_from_str "1RB0LD_0RC1LG_0RD1RC_1LE0LB_0LA0LF_0LA0LC_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1RG_0LD1LC_1RE0RB_0RA0RF_0RA0RC_0RF---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3855_05 : ~halts (TM_from_str "1RB0LD_0RC1RA_1LD0RG_1RE1LD_0RA0LF_1LB1LF_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LA_1RD0LG_1LE1RD_0LA0RF_1RB1RF_---0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3855_06 : ~halts (TM_from_str "1RB0LD_0RC1RD_1LA1RB_1RE0LA_1LD1RF_0RG---_1RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LD_1RA1LB_1LE0RA_1RD1LF_0LG---_1LA1LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3855_07 : ~halts (TM_from_str "1RB0LD_0RC1RE_1LD---_1LA1RF_1LE0RF_1LD0LG_0RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LE_1RD---_1RA1LF_1RE0LF_1RD0RG_0LA0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3855_08 : ~halts (TM_from_str "1RB0LD_0RC1RE_1LD0LG_1LA1RC_1LE0RF_1LD1RB_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LE_1RD0RG_1RA1LC_1RE0LF_1RD1LB_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3855_09 : ~halts (TM_from_str "1RB0LD_0RC1RF_1LC1RD_1RE0LA_1RB0LF_0RA1RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LF_1RC1LD_1LE0RA_1LB0RF_0LA1LG_1LA---") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3855_10 : ~halts (TM_from_str "1RB0LD_1LB0LC_1LA1RD_1RE1LA_0RF---_1LC1RG_0LA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RB0RC_1RA1LD_1LE1RA_0LF---_1RC1LG_0RA0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3855_11 : ~halts (TM_from_str "1RB0LD_1LC0LD_1RA0LB_1LF1RE_0RC1LC_---0LG_0LE1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0RD_1LA0RB_1RF1LE_0LC1RC_---0RG_0RE1RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3855_12 : ~halts (TM_from_str "1RB0LD_1LC0LF_---1LD_1LE0RD_0LF0LB_1RF1RG_0RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0RF_---1RD_1RE0LD_0RF0RB_1LF1LG_0LA0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3855_13 : ~halts (TM_from_str "1RB0LD_1LC0LF_0LD0LC_1RE0RB_1RD0RF_0RG1RA_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0RF_0RD0RC_1LE0LB_1LD0LF_0LG1LA_0RA---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3855_14 : ~halts (TM_from_str "1RB0LD_1LC0LF_0LE0RD_---1LB_1LA0LB_1RA0RG_1RF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0RF_0RE0LD_---1RB_1RA0RB_1LA0LG_1LF1LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3855_15 : ~halts (TM_from_str "1RB0LD_1LC0RA_1LA1LA_0RE0LG_1RF0LD_0RB0LF_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LA_1RA1RA_0LE0RG_1LF0RD_0LB0RF_1RD---") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3855_16 : ~halts (TM_from_str "1RB0LD_1LC0RA_1LA1LA_0RE0LG_1RF1RF_0RB0LF_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LA_1RA1RA_0LE0RG_1LF1LF_0LB0RF_1RD---") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3855_17 : ~halts (TM_from_str "1RB0LD_1LC0RA_1RE1LA_0LE0LC_0LF1RF_1LA1RG_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LA_1LE1RA_0RE0RC_0RF1LF_1RA1LG_0LB---") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3855_18 : ~halts (TM_from_str "1RB0LD_1LC0RD_0LE1LA_1RA0RB_0LF1LC_1LG0LD_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LD_0RE1RA_1LA0LB_0RF1RC_1RG0RD_0RD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3855_19 : ~halts (TM_from_str "1RB0LD_1LC0RE_1LA1RA_1LC0LC_0RF1RG_1LD---_0LG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LE_1RA1LA_1RC0RC_0LF1LG_1RD---_0RG0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3855_20 : ~halts (TM_from_str "1RB0LD_1LC0RE_1LF0RD_1LG0LE_0RB1LA_1LA---_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LE_1RF0LD_1RG0RE_0LB1RA_1RA---_1RA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3855_21 : ~halts (TM_from_str "1RB0LD_1LC0RE_1LF1RD_1LG0LB_1RC1LA_---1RC_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LE_1RF1LD_1RG0RB_1LC1RA_---1LC_1RA1RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3855_22 : ~halts (TM_from_str "1RB0LD_1LC0RF_0LD0LB_1RE1LE_0RA1LG_1RD1RB_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LF_0RD0RB_1LE1RE_0LA1RG_1LD1LB_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3855_23 : ~halts (TM_from_str "1RB0LD_1RC0LB_0RD1RG_1LE1RB_0LF0RD_0RA0LE_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0RB_0LD1LG_1RE1LB_0RF0LD_0LA0RE_0LA---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3855_24 : ~halts (TM_from_str "1RB0LD_1RC0LB_1LD0RD_0RE0LA_0LF1RG_1RA1LA_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0RB_1RD0LD_0LE0RA_0RF1LG_1LA1RA_0LF---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
