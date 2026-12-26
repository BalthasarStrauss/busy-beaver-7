(* CTL7D_1789.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1789) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1789_00 : ~halts (TM_from_str "1RB1RF_0RC0RA_1LD0LG_0RD0LE_1LA---_0RB1RG_1LC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0LA_1RD0RG_0LD0RE_1RA---_0LB1LG_1RC0RC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1789_01 : ~halts (TM_from_str "1RB1RF_0RC0RA_1LD0RD_1LE0LF_1RB0LD_0LG1LF_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0LA_1RD0LD_1RE0RF_1LB0RD_0RG1RF_---1RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1789_02 : ~halts (TM_from_str "1RB1RF_0RC0RA_1LD0RD_1LE0LF_1RB0LD_1LG1LF_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0LA_1RD0LD_1RE0RF_1LB0RD_1RG1RF_---0LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1789_03 : ~halts (TM_from_str "1RB1RF_0RC0RA_1LD0RG_1LE0LE_1RB0LD_0LG0LA_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0LA_1RD0LG_1RE0RE_1LB0RD_0RG0RA_---1RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1789_04 : ~halts (TM_from_str "1RB1RF_0RC0RA_1LD0RG_1LE0LE_1RB0LD_0LG0LG_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0LA_1RD0LG_1RE0RE_1LB0RD_0RG0RG_---1RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1789_05 : ~halts (TM_from_str "1RB1RF_0RC0RA_1LD0RG_1LE1LC_1RF0LD_0RD1RB_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0LA_1RD0LG_1RE1RC_1LF0RD_0LD1LB_---1RF") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1789_06 : ~halts (TM_from_str "1RB1RF_0RC0RA_1LD1LA_1LE0LD_1LA0LE_1RG1RC_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0LA_1RD1RA_1RE0RD_1RA0RE_1LG1LC_0LB---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1789_07 : ~halts (TM_from_str "1RB1RF_0RC0RA_1LD1RD_1LE0LD_1LA0LC_1RB1RG_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0LA_1RD1LD_1RE0RD_1RA0RC_1LB1LG_0RB---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1789_08 : ~halts (TM_from_str "1RB1RF_0RC0RA_1LD1RD_1LE0LD_1LF0LC_1RB0RG_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0LA_1RD1LD_1RE0RD_1RF0RC_1LB0LG_1LB---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1789_09 : ~halts (TM_from_str "1RB1RF_0RC0RA_1LD1RD_1LE0LD_1LF0LC_1RB1RG_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0LA_1RD1LD_1RE0RD_1RF0RC_1LB1LG_0RB---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1789_10 : ~halts (TM_from_str "1RB1RF_0RC0RA_1LD1RG_1LE0LE_1RB0LD_1LG0LA_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0LA_1RD1LG_1RE0RE_1LB0RD_1RG0RA_---0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1789_11 : ~halts (TM_from_str "1RB1RF_0RC0RA_1RD1LA_1LE1LG_1RF0LE_1LC1RC_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0LA_1LD1RA_1RE1RG_1LF0RE_1RC1LC_---1RD") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1789_12 : ~halts (TM_from_str "1RB1RF_0RC0RB_0LD0RG_0LE1LD_1RA1LE_1LF1RD_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0LB_0RD0LG_0RE1RD_1LA1RE_1RF1LD_---0RF") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1789_13 : ~halts (TM_from_str "1RB1RF_0RC0RC_1LD1RA_1LE1LA_0RA0LD_0RG0RC_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0LC_1RD1LA_1RE1RA_0LA0RD_0LG0LC_---1RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1789_14 : ~halts (TM_from_str "1RB1RF_0RC0RC_1LD1RA_1LE1LA_1LB0LD_0RG0RC_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0LC_1RD1LA_1RE1RA_1RB0RD_0LG0LC_---1RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1789_15 : ~halts (TM_from_str "1RB1RF_0RC0RC_1LD1RA_1LE1LA_1LB0LD_0RG0RC_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0LC_1RD1LA_1RE1RA_1RB0RD_0LG0LC_---1RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1789_16 : ~halts (TM_from_str "1RB1RF_0RC0RC_1LD1RG_1LE1LC_0RA0LD_1RD0RA_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0LC_1RD1LG_1RE1RC_0LA0RD_1LD0LA_---0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1789_17 : ~halts (TM_from_str "1RB1RF_0RC0RC_1RD0LD_1RE1LG_1LA0LB_1RD1LF_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0LC_1LD0RD_1LE1RG_1RA0RB_1LD1RF_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1789_18 : ~halts (TM_from_str "1RB1RF_0RC0RC_1RD0RE_1LE---_1LA1LE_0RG0LG_1LE0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0LC_1LD0LE_1RE---_1RA1RE_0LG0RG_1RE0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1789_19 : ~halts (TM_from_str "1RB1RF_0RC0RD_1LA0LC_1RE1LB_1LF1RA_---0LG_1RC1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0LD_1RA0RC_1LE1RB_1RF1LA_---0RG_1LC1RD") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1789_20 : ~halts (TM_from_str "1RB1RF_0RC0RD_1LA0LF_1LD1LE_0LF0LC_1RG0LC_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0LD_1RA0RF_1RD1RE_0RF0RC_1LG0RC_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1789_21 : ~halts (TM_from_str "1RB1RF_0RC0RD_1LA1RC_1RE0LC_1LD---_1LG0RF_0LG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0LD_1RA1LC_1LE0RC_1RD---_1RG0LF_0RG0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1789_22 : ~halts (TM_from_str "1RB1RF_0RC0RD_1LC1LD_1LE1RG_1RA1LB_1RA0LC_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0LD_1RC1RD_1RE1LG_1LA1RB_1LA0RC_---0LF") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1789_23 : ~halts (TM_from_str "1RB1RF_0RC0RD_1LD0LE_1RE0LC_1RA1LC_0LE0RG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0LD_1RD0RE_1LE0RC_1LA1RC_0RE0LG_0LC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1789_24 : ~halts (TM_from_str "1RB1RF_0RC0RD_1LD0LE_1RE0LC_1RA1LC_0RC0RG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0LD_1RD0RE_1LE0RC_1LA1RC_0LC0LG_0LC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
