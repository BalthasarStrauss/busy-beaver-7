(* CTL7D_1169.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1169) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1169_00 : ~halts (TM_from_str "1RB1LD_1LC1LE_1LA1RC_1LA0LA_1RC1RF_0RG0RE_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1RE_1RA1LC_1RA0RA_1LC1LF_0LG0LE_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1169_01 : ~halts (TM_from_str "1RB1LD_1LC1LG_0LD0LC_0LE0RG_1RE0RF_1RG---_0LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1RG_0RD0RC_0RE0LG_1LE0LF_1LG---_0RG1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1169_02 : ~halts (TM_from_str "1RB1LD_1LC1RA_1LA1LC_1RE0LE_1LC1RF_0RG1RB_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LA_1RA1RC_1LE0RE_1RC1LF_0LG1LB_---0LD") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1169_03 : ~halts (TM_from_str "1RB1LD_1LC1RB_1LE1LA_1RF0LC_0LD1LG_1LF0RA_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LB_1RE1RA_1LF0RC_0RD1RG_1RF0LA_---1RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1169_04 : ~halts (TM_from_str "1RB1LD_1LC1RD_1LA0LB_1LF0LE_---0RF_0RG1LC_1RB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LD_1RA0RB_1RF0RE_---0LF_0LG1RC_1LB1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1169_05 : ~halts (TM_from_str "1RB1LD_1LC1RE_1LF1RA_0LF1LA_1RG0RC_0RA0LD_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LE_1RF1LA_0RF1RA_1LG0LC_0LA0RD_0RC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1169_06 : ~halts (TM_from_str "1RB1LD_1LC1RE_1LG0RA_1RE0LE_0RB1LF_---0LD_0RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LE_1RG0LA_1LE0RE_0LB1RF_---0RD_0LA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1169_07 : ~halts (TM_from_str "1RB1LD_1LC1RE_1RA0RD_1RE1LD_0RB1LF_---0LG_1RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LE_1LA0LD_1LE1RD_0LB1RF_---0RG_1LE0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1169_08 : ~halts (TM_from_str "1RB1LD_1LC1RF_1LG0RA_1LE1LF_1LA0LD_0LC0RE_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LF_1RG0LA_1RE1RF_1RA0RD_0RC0LE_1LD---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1169_09 : ~halts (TM_from_str "1RB1LD_1RC---_1LA0RD_1LE1RC_1RG0LF_1LG0LE_1RC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC---_1RA0LD_1RE1LC_1LG0RF_1RG0RE_1LC0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1169_10 : ~halts (TM_from_str "1RB1LD_1RC0LC_0LD1LG_1RF1LE_1LD0LB_---0RG_1RG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RC_0RD1RG_1LF1RE_1RD0RB_---0LG_1LG0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1169_11 : ~halts (TM_from_str "1RB1LD_1RC0LF_1LA1RE_1RE0LA_1RB0RC_---1LG_1RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RF_1RA1LE_1LE0RA_1LB0LC_---1RG_1LA0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1169_12 : ~halts (TM_from_str "1RB1LD_1RC0RE_0LA0RF_1RF1LA_1RF1LC_1LG1RB_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LE_0RA0LF_1LF1RA_1LF1RC_1RG1LB_0RD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1169_13 : ~halts (TM_from_str "1RB1LD_1RC0RE_0RD1LF_1LE1RD_1LB0LC_1LG0LB_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LE_0LD1RF_1RE1LD_1RB0RC_1RG0RB_---0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1169_14 : ~halts (TM_from_str "1RB1LD_1RC0RE_1LA---_1LF1RB_0RD1RD_0LG1LG_0RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LE_1RA---_1RF1LB_0LD1LD_0RG1RG_0LA0RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1169_15 : ~halts (TM_from_str "1RB1LD_1RC0RE_1LA0LF_1LF0LC_1RC---_1RG0LD_0RC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LE_1RA0RF_1RF0RC_1LC---_1LG0RD_0LC0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1169_16 : ~halts (TM_from_str "1RB1LD_1RC0RF_1LA0RD_---0LE_1LC1LA_1LC1RG_0LB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LF_1RA0LD_---0RE_1RC1RA_1RC1LG_0RB1LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1169_17 : ~halts (TM_from_str "1RB1LD_1RC0RF_1LD---_1RG0LE_1LD0LF_1RD1LA_1RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LF_1RD---_1LG0RE_1RD0RF_1LD1RA_1LA0LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1169_18 : ~halts (TM_from_str "1RB1LD_1RC0RG_1RD0RG_1LA1LE_0LF1RF_---0LA_0LC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LG_1LD0LG_1RA1RE_0RF1LF_---0RA_0RC1LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1169_19 : ~halts (TM_from_str "1RB1LD_1RC1LD_1LB0RE_0LA0LB_0LA1RF_0RG0LC_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1RD_1RB0LE_0RA0RB_0RA1LF_0LG0RC_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1169_20 : ~halts (TM_from_str "1RB1LD_1RC1LE_1LA1LC_---0RE_1RF1RE_1LG1RA_1LE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1RE_1RA1RC_---0LE_1LF1LE_1RG1LA_1RE0RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1169_21 : ~halts (TM_from_str "1RB1LD_1RC1RB_1RD0RB_0RE0LD_1LF1RG_1LA0RF_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LB_1LD0LB_0LE0RD_1RF1LG_1RA0LF_---0RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1169_22 : ~halts (TM_from_str "1RB1LD_1RC1RB_1RD0RE_1LA0LA_0RF1LC_---1LG_1LG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LB_1LD0LE_1RA0RA_0LF1RC_---1RG_1RG0LB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1169_23 : ~halts (TM_from_str "1RB1LD_1RC1RB_1RD0RG_0RE0LD_1LF0RF_1LA1LA_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LB_1LD0LG_0LE0RD_1RF0LF_1RA1RA_---1RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1169_24 : ~halts (TM_from_str "1RB1LD_1RC1RD_0LA1RF_1LA0LE_1LD0RA_1RA1RG_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LD_0RA1LF_1RA0RE_1RD0LA_1LA1LG_---0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
