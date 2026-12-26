(* CTL7D_1978.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1978) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1978_00 : ~halts (TM_from_str "1RB1RG_0RC1RC_1LD1RE_1RC1LG_1LE0LF_---0RA_1LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC1LC_1RD1LE_1LC1RG_1RE0RF_---0LA_1RA0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1978_01 : ~halts (TM_from_str "1RB1RG_0RC1RD_0LC1RD_1LE0RA_1LF0LE_1RD0LF_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC1LD_0RC1LD_1RE0LA_1RF0RE_1LD0RF_0RD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1978_02 : ~halts (TM_from_str "1RB1RG_0RC1RD_0LD---_1LE0RF_1LF0LB_0RA0LE_0RD1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC1LD_0RD---_1RE0LF_1RF0RB_0LA0RE_0LD1LF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1978_03 : ~halts (TM_from_str "1RB1RG_0RC1RD_0LD1RD_1LE0RA_1LF0LE_1RD0LF_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC1LD_0RD1LD_1RE0LA_1RF0RE_1LD0RF_0RD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1978_04 : ~halts (TM_from_str "1RB1RG_0RC1RD_1LA0RD_1LE1RA_1RC0LF_1RE0LE_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC1LD_1RA0LD_1RE1LA_1LC0RF_1LE0RE_---1RE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1978_05 : ~halts (TM_from_str "1RB1RG_0RC1RD_1LD0LF_0LE0RA_1RA0LC_1RB1LE_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC1LD_1RD0RF_0RE0LA_1LA0RC_1LB1RE_1LE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1978_06 : ~halts (TM_from_str "1RB1RG_0RC1RD_1LD1LA_1LE1RF_1RC0LE_1RA0RB_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC1LD_1RD1RA_1RE1LF_1LC0RE_1LA0LB_---0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1978_07 : ~halts (TM_from_str "1RB1RG_0RC1RE_0LD0LC_1LE1LD_1RA1RF_---1LC_0RE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC1LE_0RD0RC_1RE1RD_1LA1LF_---1RC_0LE0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1978_08 : ~halts (TM_from_str "1RB1RG_0RC1RE_0LD0LC_1LE1LD_1RA1RF_---1LC_0RE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC1LE_0RD0RC_1RE1RD_1LA1LF_---1RC_0LE1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1978_09 : ~halts (TM_from_str "1RB1RG_0RC1RE_0LD1LA_0RE0LG_0RF1LD_1LF1RB_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC1LE_0RD1RA_0LE0RG_0LF1RD_1RF1LB_---1RC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1978_10 : ~halts (TM_from_str "1RB1RG_0RC1RE_0RD0LF_1RE1RF_1LF0LA_0LC0LE_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC1LE_0LD0RF_1LE1LF_1RF0RA_0RC0RE_0LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1978_11 : ~halts (TM_from_str "1RB1RG_0RC1RE_1LD0LA_1RB0LF_1LD0LC_1RA0LD_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC1LE_1RD0RA_1LB0RF_1RD0RC_1LA0RD_0LF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1978_12 : ~halts (TM_from_str "1RB1RG_0RC1RE_1LD0LF_0LE0LC_1RA0LD_0RE0RC_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC1LE_1RD0RF_0RE0RC_1LA0RD_0LE0LC_0LD---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1978_13 : ~halts (TM_from_str "1RB1RG_0RC1RE_1LD0LG_1RB1LE_1LF1RG_---1LC_1LC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC1LE_1RD0RG_1LB1RE_1RF1LG_---1RC_1RC0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1978_14 : ~halts (TM_from_str "1RB1RG_0RC1RE_1LD0RA_1LB1LC_0RF0LE_0LC---_0RA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC1LE_1RD0LA_1RB1RC_0LF0RE_0RC---_0LA0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1978_15 : ~halts (TM_from_str "1RB1RG_0RC1RE_1LD0RA_1LB1LC_0RF0LE_0LC---_1LA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC1LE_1RD0LA_1RB1RC_0LF0RE_0RC---_1RA0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1978_16 : ~halts (TM_from_str "1RB1RG_0RC1RE_1LD0RA_1LB1LC_0RF0LE_0LC---_1RF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC1LE_1RD0LA_1RB1RC_0LF0RE_0RC---_1LF0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1978_17 : ~halts (TM_from_str "1RB1RG_0RC1RE_1LD1LG_1LE---_1RA1LF_1LG0RE_1LC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC1LE_1RD1RG_1RE---_1LA1RF_1RG0LE_1RC0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1978_18 : ~halts (TM_from_str "1RB1RG_0RC1RE_1LD1RB_1LB0LF_1RA0LD_0RG0LA_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC1LE_1RD1LB_1RB0RF_1LA0RD_0LG0RA_0RC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1978_19 : ~halts (TM_from_str "1RB1RG_0RC1RE_1LD1RB_1LB0LF_1RA0LD_1LD0LA_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC1LE_1RD1LB_1RB0RF_1LA0RD_1RD0RA_0RC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1978_20 : ~halts (TM_from_str "1RB1RG_0RC1RE_1RD1LF_1LB0RA_1RD1LC_1RG1LC_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC1LE_1LD1RF_1RB0LA_1LD1RC_1LG1RC_---0RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1978_21 : ~halts (TM_from_str "1RB1RG_0RC1RF_0LD1LC_1LE1LG_1LA0LE_0RA---_1RA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC1LF_0RD1RC_1RE1RG_1RA0RE_0LA---_1LA0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1978_22 : ~halts (TM_from_str "1RB1RG_0RC1RF_1LD---_1LE0LE_1RB0LD_0LF0RA_1RD1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC1LF_1RD---_1RE0RE_1LB0RD_0RF0LA_1LD1LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1978_23 : ~halts (TM_from_str "1RB1RG_0RC1RF_1LD0RA_1LE0LE_1RF0LD_1RC0RE_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC1LF_1RD0LA_1RE0RE_1LF0RD_1LC0LE_1RF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1978_24 : ~halts (TM_from_str "1RB1RG_0RC1RF_1LD0RB_1LE1LG_1RA0LE_0RC1RE_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC1LF_1RD0LB_1RE1RG_1LA0RE_0LC1LE_---1RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
