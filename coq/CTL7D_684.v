(* CTL7D_684.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 684) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_684_00 : ~halts (TM_from_str "1RB0RE_1RC0RC_1LD1RG_1LE0LD_1RA0LF_1RE0RC_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0LC_1RD1LG_1RE0RD_1LA0RF_1LE0LC_1LB---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_684_01 : ~halts (TM_from_str "1RB0RE_1RC0RC_1RD0RA_0LA0LF_1LD0LD_1LG1LD_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0LC_1LD0LA_0RA0RF_1RD0RD_1RG1RD_---1RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_684_02 : ~halts (TM_from_str "1RB0RE_1RC0RC_1RD0RG_1LA0LE_1LD1LF_1LD---_0RA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0LC_1LD0LG_1RA0RE_1RD1RF_1RD---_0LA1RA") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_684_03 : ~halts (TM_from_str "1RB0RE_1RC0RD_0LD0LF_1LF0RE_1LC0LD_1RG1LC_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0LD_0RD0RF_1RF0LE_1RC0RD_1LG1RC_---1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_684_04 : ~halts (TM_from_str "1RB0RE_1RC0RD_0RD0LE_1LE1RB_0LF0RG_1LC0LB_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0LD_0LD0RE_1RE1LB_0RF0LG_1RC0RB_1LA---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_684_05 : ~halts (TM_from_str "1RB0RE_1RC0RD_1LB0RF_0LC1LE_1LD1LG_1RC1RA_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0LD_1RB0LF_0RC1RE_1RD1RG_1LC1LA_0RE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_684_06 : ~halts (TM_from_str "1RB0RE_1RC0RD_1LB1RA_---1LC_0LF0LE_0RB1LG_1RE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0LD_1RB1LA_---1RC_0RF0RE_0LB1RG_1LE1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_684_07 : ~halts (TM_from_str "1RB0RE_1RC0RD_1LB1RA_---1LC_1RC0LF_0LG0LE_1RE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0LD_1RB1LA_---1RC_1LC0RF_0RG0RE_1LE1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_684_08 : ~halts (TM_from_str "1RB0RE_1RC0RD_1LD0LC_1RG0LE_1LF1LF_0RC1RA_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0LD_1RD0RC_1LG0RE_1RF1RF_0LC1LA_---1LF") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_684_09 : ~halts (TM_from_str "1RB0RE_1RC0RD_1LD0RG_0LF0LA_1LC0LG_0LB---_0RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0LD_1RD0LG_0RF0RA_1RC0RG_0RB---_0LA0RA") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_684_10 : ~halts (TM_from_str "1RB0RE_1RC0RD_1LD1LE_0RA0LC_1LF0LG_1LC1LG_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0LD_1RD1RE_0LA0RC_1RF0RG_1RC1RG_1LD---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_684_11 : ~halts (TM_from_str "1RB0RE_1RC0RD_1RD1LC_1LE0LB_1RA0LF_1RC0LG_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0LD_1LD1RC_1RE0RB_1LA0RF_1LC0RG_---0RC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_684_12 : ~halts (TM_from_str "1RB0RE_1RC0RF_0LD0RA_1LB0LA_1LC---_1RG0LD_0RA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0LF_0RD0LA_1RB0RA_1RC---_1LG0RD_0LA1LA") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_684_13 : ~halts (TM_from_str "1RB0RE_1RC0RF_0LD1RG_0RF1LE_0LC1LD_1RA0RD_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0LF_0RD1LG_0LF1RE_0RC1RD_1LA0LD_1LF---") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_684_14 : ~halts (TM_from_str "1RB0RE_1RC0RF_0RD---_1LE1RE_1LF0LD_0RG0LE_0LB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0LF_0LD---_1RE1LE_1RF0RD_0LG0RE_0RB1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_684_15 : ~halts (TM_from_str "1RB0RE_1RC0RF_1LD---_1LF0RA_1RD0RF_1LG0LD_1RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0LF_1RD---_1RF0LA_1LD0LF_1RG0RD_1LA0RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_684_16 : ~halts (TM_from_str "1RB0RE_1RC0RF_1LD0LD_1LE0LC_1RA0LD_1RG---_1LD0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0LF_1RD0RD_1RE0RC_1LA0RD_1LG---_1RD0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_684_17 : ~halts (TM_from_str "1RB0RE_1RC0RF_1LD0LE_0LA1LD_0RG0LF_0LD1LA_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0LF_1RD0RE_0RA1RD_0LG0RF_0RD1RA_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_684_18 : ~halts (TM_from_str "1RB0RE_1RC0RF_1LD0RB_1LE0LC_1RA0LD_1LE1RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0LF_1RD0LB_1RE0RC_1LA0RD_1RE1LG_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_684_19 : ~halts (TM_from_str "1RB0RE_1RC0RF_1LD1LD_1LE0LC_1RA0LD_1RG---_1RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0LF_1RD1RD_1RE0RC_1LA0RD_1LG---_1LA0LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_684_20 : ~halts (TM_from_str "1RB0RE_1RC0RF_1LD1LE_0LE0LC_1RA0LD_0RC0RG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0LF_1RD1RE_0RE0RC_1LA0RD_0LC0LG_0LC---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_684_21 : ~halts (TM_from_str "1RB0RE_1RC0RF_1LD1LG_1RA1LE_0RF0LC_---1RD_1LC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0LF_1RD1RG_1LA1RE_0LF0RC_---1LD_1RC1RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_684_22 : ~halts (TM_from_str "1RB0RE_1RC0RF_1LD1RC_1LB0LE_1RA1LD_1RG1RC_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0LF_1RD1LC_1RB0RE_1LA1RD_1LG1LC_---0LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_684_23 : ~halts (TM_from_str "1RB0RE_1RC0RF_1RD---_1LA0LG_1RA0LF_1LD1RA_0RF1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0LF_1LD---_1RA0RG_1LA0RF_1RD1LA_0LF1RE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_684_24 : ~halts (TM_from_str "1RB0RE_1RC0RF_1RD0RE_1LE1LA_1LA0LD_0LA0RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0LF_1LD0LE_1RE1RA_1RA0RD_0RA0LG_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
