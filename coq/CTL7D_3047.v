(* CTL7D_3047.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3047) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3047_00 : ~halts (TM_from_str "1RB0RF_1RC0RB_1RD0RA_1LE0LD_1LB0LD_1RG---_1LG0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LB_1LD0LA_1RE0RD_1RB0RD_1LG---_1RG0RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3047_01 : ~halts (TM_from_str "1RB0RF_1RC0RC_1LD0LG_1LE0LD_1RA0LB_1RC1LF_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LC_1RD0RG_1RE0RD_1LA0RB_1LC1RF_---1LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3047_02 : ~halts (TM_from_str "1RB0RG_0LC0RB_1LF1RD_1LE---_0LC0LF_1RA0LE_0RF0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC0LB_1RF1LD_1RE---_0RC0RF_1LA0RE_0LF0LC") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3047_03 : ~halts (TM_from_str "1RB0RG_0LC0RF_1RA0RD_0LE1LE_1LF1LD_1LC0LE_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC0LF_1LA0LD_0RE1RE_1RF1RD_1RC0RE_---1LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3047_04 : ~halts (TM_from_str "1RB0RG_0RC---_1LD1RD_0LE0LC_1RE0RF_1LC1RA_1RA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC---_1RD1LD_0RE0RC_1LE0LF_1RC1LA_1LA1RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3047_05 : ~halts (TM_from_str "1RB0RG_0RC0LF_1RD1LD_1RE0RA_1LF0RD_1LB0LE_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0RF_1LD1RD_1LE0LA_1RF0LD_1RB0RE_0RD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3047_06 : ~halts (TM_from_str "1RB0RG_0RC0RC_1RD0LD_0LE1LF_1LA1LD_1LC1LE_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0LC_1LD0RD_0RE1RF_1RA1RD_1RC1RE_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3047_07 : ~halts (TM_from_str "1RB0RG_0RC1RC_1LD0LF_1RB0LE_1RA0LD_1RB0RE_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1LC_1RD0RF_1LB0RE_1LA0RD_1LB0LE_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3047_08 : ~halts (TM_from_str "1RB0RG_1LC---_1LG0LD_1RE0LC_0RF0RA_0LG1RF_1LD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC---_1RG0RD_1LE0RC_0LF0LA_0RG1LF_1RD1RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3047_09 : ~halts (TM_from_str "1RB0RG_1LC0RA_0RF0LD_1LE---_0LC0RC_1LG1LE_1LA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LA_0LF0RD_1RE---_0RC0LC_1RG1RE_1RA0LC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3047_10 : ~halts (TM_from_str "1RB0RG_1LC0RA_1LD1LD_1LE1LC_0RF0LD_---1RG_1RE1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LA_1RD1RD_1RE1RC_0LF0RD_---1LG_1LE1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3047_11 : ~halts (TM_from_str "1RB0RG_1LC0RD_1RE1LA_1LB0RC_1RF0LE_0LC1RA_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LD_1LE1RA_1RB0LC_1LF0RE_0RC1LA_---1RB") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3047_12 : ~halts (TM_from_str "1RB0RG_1LC0RE_1LD0LD_1RA0LC_0RF1RD_0LD0LC_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LE_1RD0RD_1LA0RC_0LF1LD_0RD0RC_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3047_13 : ~halts (TM_from_str "1RB0RG_1LC0RE_1LD0LD_1RA0LC_1RF0RD_0LF1RA_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LE_1RD0RD_1LA0RC_1LF0LD_0RF1LA_1LE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3047_14 : ~halts (TM_from_str "1RB0RG_1LC0RF_0LD1LD_1LE0LB_0LF0LC_0RA0LF_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LF_0RD1RD_1RE0RB_0RF0RC_0LA0RF_0LE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3047_15 : ~halts (TM_from_str "1RB0RG_1LC1RA_0RA0LD_1LA1LE_---0LF_0LC0LC_0RG0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LA_0LA0RD_1RA1RE_---0RF_0RC0RC_0LG0RF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3047_16 : ~halts (TM_from_str "1RB0RG_1LC1RA_1LD0LC_1LE1LD_0LF0RB_1RA---_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LA_1RD0RC_1RE1RD_0RF0LB_1LA---_1LA0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3047_17 : ~halts (TM_from_str "1RB0RG_1LC1RA_1LE1LD_1LC0RE_1LF0LC_1RA---_0LF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LA_1RE1RD_1RC0LE_1RF0RC_1LA---_0RF1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3047_18 : ~halts (TM_from_str "1RB0RG_1LC1RA_1RD0LC_1LE0RB_0RC0LF_0LB0LF_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LA_1LD0RC_1RE0LB_0LC0RF_0RB0RF_1LE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3047_19 : ~halts (TM_from_str "1RB0RG_1LC1RF_1RF0LD_0RE0LC_0LB1RA_1RA0RC_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LF_1LF0RD_0LE0RC_0RB1LA_1LA0LC_1LE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3047_20 : ~halts (TM_from_str "1RB0RG_1RC0LB_1RD0LC_1RE0RA_1LF0RF_---1LB_1LC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RB_1LD0RC_1LE0LA_1RF0LF_---1RB_1RC1RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3047_21 : ~halts (TM_from_str "1RB0RG_1RC0RA_1LD---_0LE1LE_1RB0LF_1LE0RG_0LD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LA_1RD---_0RE1RE_1LB0RF_1RE0LG_0RD0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3047_22 : ~halts (TM_from_str "1RB0RG_1RC0RE_1LD0RF_0LE0LD_1LA1RB_0RC1RA_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LE_1RD0LF_0RE0RD_1RA1LB_0LC1LA_---0LF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3047_23 : ~halts (TM_from_str "1RB0RG_1RC0RF_1RD1LD_1RE0LE_1LF1LD_1RG1LC_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LF_1LD1RD_1LE0RE_1RF1RD_1LG1RC_---1LA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3047_24 : ~halts (TM_from_str "1RB0RG_1RC1LB_1RD0LE_0LB0RA_0LC0LF_1RB1LC_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1RB_1LD0RE_0RB0LA_0RC0RF_1LB1RC_0LB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
