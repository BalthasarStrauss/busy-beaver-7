(* CTL7D_613.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 613) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_613_00 : ~halts (TM_from_str "1RB0LG_1RC1RD_1LD0RF_1LE0LD_0LA0LC_1RC0RF_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LD_1RD0LF_1RE0RD_0RA0RC_1LC0LF_0RB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_613_01 : ~halts (TM_from_str "1RB0LG_1RC1RF_1LD0LB_0LE0LD_1RE1LC_0RA1RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LF_1RD0RB_0RE0RD_1LE1RC_0LA1LG_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_613_02 : ~halts (TM_from_str "1RB0RA_0LC0LB_0RF1LD_1LE1LG_1RF---_1RA1RC_1RC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0RB_0LF1RD_1RE1RG_1LF---_1LA1LC_1LC1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_613_03 : ~halts (TM_from_str "1RB0RA_0LC0LD_0RF0LD_1LE1LG_1LC---_1LA1RF_1LG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0RD_0LF0RD_1RE1RG_1RC---_1RA1LF_1RG0LC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_613_04 : ~halts (TM_from_str "1RB0RA_0LC0LD_0RF1LD_1RE1LG_1RF0LE_1RA---_1LG1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0RD_0LF1RD_1LE1RG_1LF0RE_1LA---_1RG1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_613_05 : ~halts (TM_from_str "1RB0RA_0LC0LF_1LC1LD_0LE1LF_0RF1LG_1RA0RB_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0RF_1RC1RD_0RE1RF_0LF1RG_1LA0LB_1RE---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_613_06 : ~halts (TM_from_str "1RB0RA_0LC0LG_1LC1LD_0LE1LE_0RF0LF_1RA1RG_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0RG_1RC1RD_0RE1RE_0LF0RF_1LA1LG_---0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_613_07 : ~halts (TM_from_str "1RB0RA_0LC0RC_1RE0LD_1LC1LD_0RF0RA_1RG1RA_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0LC_1LE0RD_1RC1RD_0LF0LA_1LG1LA_1RB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_613_08 : ~halts (TM_from_str "1RB0RA_0LC0RF_1LD1LC_0RE0LB_1LG1RA_1RG0RD_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0LF_1RD1RC_0LE0RB_1RG1LA_1LG0LD_0RA---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_613_09 : ~halts (TM_from_str "1RB0RA_0LC1RF_1RE1LD_0LB1LG_0RB---_0RA0LF_1LD1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC1LF_1LE1RD_0RB1RG_0LB---_0LA0RF_1RD1RE") (RWL_mod_FAR 20000 10000 2 3200 2 3 3 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_613_10 : ~halts (TM_from_str "1RB0RA_0RC0LE_1LD0LF_1LB1RA_0LB0LG_1RC0LD_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC0RE_1RD0RF_1RB1LA_0RB0RG_1LC0RD_1RC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_613_11 : ~halts (TM_from_str "1RB0RA_0RC0RD_0LD1RE_0LE0RF_1RA1LF_0LG1LC_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC0LD_0RD1LE_0RE0LF_1LA1RF_0RG1RC_1RD---") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_613_12 : ~halts (TM_from_str "1RB0RA_1LC0LF_1RD0LB_1RA1LE_---0LC_0RC1LG_1LG1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0RF_1LD0RB_1LA1RE_---0RC_0LC1RG_1RG1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_613_13 : ~halts (TM_from_str "1RB0RA_1LC1LG_0LA1RD_0RB1LE_---0LF_1RG0LD_0RC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1RG_0RA1LD_0LB1RE_---0RF_1LG0RD_0LC0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_613_14 : ~halts (TM_from_str "1RB0RA_1LC1RA_1RD0LC_1LE0RB_0LF0LE_1LC0LG_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LA_1LD0RC_1RE0LB_0RF0RE_1RC0RG_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_613_15 : ~halts (TM_from_str "1RB0RA_1LC1RE_1LD0LC_1RA0LC_1RF---_1RG1RF_0RD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LE_1RD0RC_1LA0RC_1LF---_1LG1LF_0LD1RG") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_613_16 : ~halts (TM_from_str "1RB0RA_1LC1RE_1RB0LD_0LB1LF_0RD---_0RF0RG_1RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LE_1LB0RD_0RB1RF_0LD---_0LF0LG_1LA1LD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_613_17 : ~halts (TM_from_str "1RB0RA_1LC1RE_1RD0LC_0RB0RA_1LF0LC_0LG1LF_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LE_1LD0RC_0LB0LA_1RF0RC_0RG1RF_---1RC") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_613_18 : ~halts (TM_from_str "1RB0RA_1RC---_1RD0RC_1RE0LF_1LD0LA_0LG0LD_1RG0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC---_1LD0LC_1LE0RF_1RD0RA_0RG0RD_1LG0RC") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_613_19 : ~halts (TM_from_str "1RB0RA_1RC---_1RD1RC_1LE1RA_1RF0LE_1LG0RD_0LD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC---_1LD1LC_1RE1LA_1LF0RE_1RG0LD_0RD0RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_613_20 : ~halts (TM_from_str "1RB0RA_1RC0LG_1RD0RB_1RE1RA_1RF---_1LG0LB_1LB1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC0RG_1LD0LB_1LE1LA_1LF---_1RG0RB_1RB1RF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_613_21 : ~halts (TM_from_str "1RB0RA_1RC1LB_1LD0RE_1RB0LC_0RF1RG_---1LC_0RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC1RB_1RD0LE_1LB0RC_0LF1LG_---1RC_0LA0RF") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_613_22 : ~halts (TM_from_str "1RB0RB_0LC---_1LG0RD_1RE0LG_1RF1RC_0RC0RB_0LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0RC---_1RG0LD_1LE0RG_1LF1LC_0LC0LB_0RA0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_613_23 : ~halts (TM_from_str "1RB0RB_0RC---_1RD1RE_1LE1RA_1LF0LE_0LG1LC_1RB1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC---_1LD1LE_1RE1LA_1RF0RE_0RG1RC_1LB1LD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_613_24 : ~halts (TM_from_str "1RB0RB_0RC0LD_1RD1RF_1LE1RF_1LA0LE_1RA0RG_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC0RD_1LD1LF_1RE1LF_1RA0RE_1LA0LG_1RC---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
