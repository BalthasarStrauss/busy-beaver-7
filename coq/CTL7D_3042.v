(* CTL7D_3042.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3042) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3042_00 : ~halts (TM_from_str "1RB0RC_0LA0RA_1LD---_0LE0LD_1RF1LD_1RG0LD_1RB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RA0LA_1RD---_0RE0RD_1LF1RD_1LG0RD_1LB0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3042_01 : ~halts (TM_from_str "1RB0RC_0LA0RA_1LD1LC_1RE1LA_---0RF_1RG0LC_1LG1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RA0LA_1RD1RC_1LE1RA_---0LF_1LG0RC_1RG1LD") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3042_02 : ~halts (TM_from_str "1RB0RC_0LA1LC_1LD1RD_1LE0RA_1LF0LD_0LG1LB_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RA1RC_1RD1LD_1RE0LA_1RF0RD_0RG1RB_1LC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3042_03 : ~halts (TM_from_str "1RB0RC_0LA1RF_0LD1RA_0LE1LC_1RA1LD_1RD0RG_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RA1LF_0RD1LA_0RE1RC_1LA1RD_1LD0LG_1LF---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3042_04 : ~halts (TM_from_str "1RB0RC_0LA1RG_1RD0LF_0RE0RB_1LF---_1LC0LC_0LF1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RA1LG_1LD0RF_0LE0LB_1RF---_1RC0RC_0RF1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3042_05 : ~halts (TM_from_str "1RB0RC_0LC---_0LD1LC_1RE0LE_1RF1LA_1LC0LG_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC---_0RD1RC_1LE0RE_1LF1RA_1RC0RG_---0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3042_06 : ~halts (TM_from_str "1RB0RC_0LC---_0LD1LC_1RE0LF_0RF1RE_1RA1RG_0LC1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC---_0RD1RC_1LE0RF_0LF1LE_1LA1LG_0RC1LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3042_07 : ~halts (TM_from_str "1RB0RC_0LC---_1LD1LC_1RE0RG_1RA0RF_0RG1RG_1RE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC---_1RD1RC_1LE0LG_1LA0LF_0LG1LG_1LE0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3042_08 : ~halts (TM_from_str "1RB0RC_0RC0LA_1RD1LC_1RE1LF_1LC0LA_---0LG_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC0RA_1LD1RC_1LE1RF_1RC0RA_---0RG_1LA0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3042_09 : ~halts (TM_from_str "1RB0RC_0RC0LB_1LD1RD_1LE1RF_1LB1LE_---0RG_1LB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC0RB_1RD1LD_1RE1LF_1RB1RE_---0LG_1RB1LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3042_10 : ~halts (TM_from_str "1RB0RC_0RC0LC_1LD0RG_0LE1LE_1RF0LB_0RA---_0LD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC0RC_1RD0LG_0RE1RE_1LF0RB_0LA---_0RD0RC") (RWL_mod_FAR 40000 20000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3042_11 : ~halts (TM_from_str "1RB0RC_0RC0LD_1LD1RF_1RE1LE_1RG1LF_0RG1LB_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC0RD_1RD1LF_1LE1RE_1LG1RF_0LG1RB_---1LA") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3042_12 : ~halts (TM_from_str "1RB0RC_0RC0RF_1LD0RD_0LE0LD_1RF0LF_1RA0RG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC0LF_1RD0LD_0RE0RD_1LF0RF_1LA0LG_0RD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3042_13 : ~halts (TM_from_str "1RB0RC_0RC1LE_1RD0LD_0RE1LG_1LF1RD_1LA---_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC1RE_1LD0RD_0LE1RG_1RF1LD_1RA---_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3042_14 : ~halts (TM_from_str "1RB0RC_0RC1RC_1RD0LC_1LE0RA_---0LF_1LA1LG_1LD1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC1LC_1LD0RC_1RE0LA_---0RF_1RA1RG_1RD1RB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3042_15 : ~halts (TM_from_str "1RB0RC_0RC1RG_1LD0LF_1LE0LC_1RA0LB_0RE0LD_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC1LG_1RD0RF_1RE0RC_1LA0RB_0LE0RD_0LD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3042_16 : ~halts (TM_from_str "1RB0RC_1LB0LC_1RD0LD_1RE0LG_1LF0LA_0RE1LF_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RB0RC_1LD0RD_1LE0RG_1RF0RA_0LE1RF_---1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3042_17 : ~halts (TM_from_str "1RB0RC_1LB0LC_1RD0LD_1RE1LG_1LF0LA_0RE1LF_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RB0RC_1LD0RD_1LE1RG_1RF0RA_0LE1RF_---0LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3042_18 : ~halts (TM_from_str "1RB0RC_1LB1LC_1LD0LB_1RE1RA_0RG0RF_0RD1RA_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RB1RC_1RD0RB_1LE1LA_0LG0LF_0LD1LA_0LB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3042_19 : ~halts (TM_from_str "1RB0RC_1LC0LE_1LD0LD_1RE0LC_0LF0RG_0LF1RA_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0RE_1RD0RD_1LE0RC_0RF0LG_0RF1LA_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3042_20 : ~halts (TM_from_str "1RB0RC_1LC0LF_1RA0LD_1RE0LB_0LB1RG_1RA0RD_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0RF_1LA0RD_1LE0RB_0RB1LG_1LA0LD_0LF---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3042_21 : ~halts (TM_from_str "1RB0RC_1LC0RD_1LF0LD_1RE0LE_1RF1LG_0LA0LB_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LD_1RF0RD_1LE0RE_1LF1RG_0RA0RB_---0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3042_22 : ~halts (TM_from_str "1RB0RC_1LC0RD_1LF1LA_0LG1RE_0RB1RB_0LA0LC_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LD_1RF1RA_0RG1LE_0LB1LB_0RA0RC_0RD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3042_23 : ~halts (TM_from_str "1RB0RC_1LC0RD_1RA1LD_0RE0LF_0LE0LB_1LD1LG_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LD_1LA1RD_0LE0RF_0RE0RB_1RD1RG_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3042_24 : ~halts (TM_from_str "1RB0RC_1LC0RG_---0LD_0LE1RB_1RF1LA_1RA1RB_1RE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LG_---0RD_0RE1LB_1LF1RA_1LA1LB_1LE0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
