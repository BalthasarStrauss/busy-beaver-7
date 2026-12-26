(* CTL7D_1351.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1351) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1351_00 : ~halts (TM_from_str "1RB1RA_1LC0RA_0RD0LD_1LE1LG_0RA0LF_---0LB_0LC1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LA_0LD0RD_1RE1RG_0LA0RF_---0RB_0RC1RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1351_01 : ~halts (TM_from_str "1RB1RA_1LC0RA_0RD0LD_1LE1LG_1RA0LF_---0LB_0LC1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LA_0LD0RD_1RE1RG_1LA0RF_---0RB_0RC1RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1351_02 : ~halts (TM_from_str "1RB1RA_1LC0RA_1LA0LD_1LE1RE_0LB0LF_0LC1LG_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LA_1RA0RD_1RE1LE_0RB0RF_0RC1RG_1RC---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1351_03 : ~halts (TM_from_str "1RB1RA_1LC0RA_1LD0LD_1LE0LG_0RB0RF_---0LC_1RB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LA_1RD0RD_1RE0RG_0LB0LF_---0RC_1LB0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1351_04 : ~halts (TM_from_str "1RB1RA_1LC0RA_1LF0LD_0LE0LG_0RF1LD_0RB---_1RB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LA_1RF0RD_0RE0RG_0LF1RD_0LB---_1LB0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1351_05 : ~halts (TM_from_str "1RB1RA_1LC0RA_1RA0LD_1LE1LD_0LB0LF_0LC1LG_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LA_1LA0RD_1RE1RD_0RB0RF_0RC1RG_---1RB") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1351_06 : ~halts (TM_from_str "1RB1RA_1LC0RA_1RA0LD_1LE1LE_0LC0LF_0LG1LD_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LA_1LA0RD_1RE1RE_0RC0RF_0RG1RD_---1RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1351_07 : ~halts (TM_from_str "1RB1RA_1LC0RB_0LG1RD_---1LE_1LC0LF_1RA1LD_1LF0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LB_0RG1LD_---1RE_1RC0RF_1LA1RD_1RF0RG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1351_08 : ~halts (TM_from_str "1RB1RA_1LC0RB_1LD1LD_1LE1LG_1LF1LC_1RA1RC_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LB_1RD1RD_1RE1RG_1RF1RC_1LA1LC_---0RC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1351_09 : ~halts (TM_from_str "1RB1RA_1LC0RC_0LE1LD_0LC1LD_1RF1LG_1LG0RA_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LC_0RE1RD_0RC1RD_1LF1RG_1RG0LA_---1RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1351_10 : ~halts (TM_from_str "1RB1RA_1LC0RC_0RA0LD_0LE0LG_1LF1LF_0LC1RA_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LC_0LA0RD_0RE0RG_1RF1RF_0RC1LA_---0LA") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1351_11 : ~halts (TM_from_str "1RB1RA_1LC0RC_0RD1LD_0RE0LF_1RG1LB_0LD1LD_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LC_0LD1RD_0LE0RF_1LG1RB_0RD1RD_0LA---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1351_12 : ~halts (TM_from_str "1RB1RA_1LC0RC_1LD0RB_1LE0LG_1LF0LB_1LA0LF_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LC_1RD0LB_1RE0RG_1RF0RB_1RA0RF_---0LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1351_13 : ~halts (TM_from_str "1RB1RA_1LC0RC_1LD0RB_1LE1LG_1LF0LB_1LA0LF_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LC_1RD0LB_1RE1RG_1RF0RB_1RA0RF_---1RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1351_14 : ~halts (TM_from_str "1RB1RA_1LC0RC_1LE0LD_1LC1LG_1RF0LC_1RA0RE_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LC_1RE0RD_1RC1RG_1LF0RC_1LA0LE_---1RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1351_15 : ~halts (TM_from_str "1RB1RA_1LC0RC_1LE0RD_0RE1RC_1LF0LB_1LG0LD_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LC_1RE0LD_0LE1LC_1RF0RB_1RG0RD_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1351_16 : ~halts (TM_from_str "1RB1RA_1LC0RC_1LE1LD_0LC1LD_1LF0RA_1RE1LG_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LC_1RE1RD_0RC1RD_1RF0LA_1LE1RG_---1RF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1351_17 : ~halts (TM_from_str "1RB1RA_1LC0RC_1LF0LD_0RE0LE_0RA0LC_0LG---_1LE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LC_1RF0RD_0LE0RE_0LA0RC_0RG---_1RE1RG") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1351_18 : ~halts (TM_from_str "1RB1RA_1LC0RC_1LF0LD_0RE1LB_1RA1LG_0LE---_1LE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LC_1RF0RD_0LE1RB_1LA1RG_0RE---_1RE0RG") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1351_19 : ~halts (TM_from_str "1RB1RA_1LC0RC_1RA0LD_1LC1LE_0LF1LD_---1LG_0LD0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LC_1LA0RD_1RC1RE_0RF1RD_---1RG_0RD0LD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1351_20 : ~halts (TM_from_str "1RB1RA_1LC0RC_1RA0RD_---1LE_0LF0LD_1LC1LG_1RD1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LC_1LA0LD_---1RE_0RF0RD_1RC1RG_1LD1RF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1351_21 : ~halts (TM_from_str "1RB1RA_1LC0RC_1RA1LD_0RE1LG_---0LF_1LB1LE_1LF1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LC_1LA1RD_0LE1RG_---0RF_1RB1RE_1RF1RD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1351_22 : ~halts (TM_from_str "1RB1RA_1LC0RC_1RF0LD_1LE1LG_0RE0LB_1LC0RA_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LC_1LF0RD_1RE1RG_0LE0RB_1RC0LA_0LC---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1351_23 : ~halts (TM_from_str "1RB1RA_1LC0RC_1RG0LD_1LE0LA_0LF1LB_1LG---_1RA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LC_1LG0RD_1RE0RA_0RF1RB_1RG---_1LA0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1351_24 : ~halts (TM_from_str "1RB1RA_1LC0RD_---0LD_1RA1LE_0LF0LB_1LA1LG_0RE0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LD_---0RD_1LA1RE_0RF0RB_1RA1RG_0LE0LD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
