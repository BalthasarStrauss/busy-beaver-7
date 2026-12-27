(* CTL7D_3718.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3718) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3718_00 : ~halts (TM_from_str "1RB1LG_0LC0LE_0RD0LC_1RE---_1LB0RF_1RG1LA_0RC1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC0RE_0LD0RC_1LE---_1RB0LF_1LG1RA_0LC1LF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3718_01 : ~halts (TM_from_str "1RB1LG_0LC0LF_1RD1LC_0RE1RD_1LA1RE_1RC1LG_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC0RF_1LD1RC_0LE1LD_1RA1LE_1LC1RG_---1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3718_02 : ~halts (TM_from_str "1RB1LG_0LC0RD_0LA1LD_0RE1LC_0LF1RE_---1RA_1LD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC0LD_0RA1RD_0LE1RC_0RF1LE_---1LA_1RD1RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3718_03 : ~halts (TM_from_str "1RB1LG_0LC0RD_0LA1LD_0RE1LC_0LF1RE_---1RA_1RD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC0LD_0RA1RD_0LE1RC_0RF1LE_---1LA_1LD1RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3718_04 : ~halts (TM_from_str "1RB1LG_0LC0RE_0LE0RD_1LB0RF_1LA1LF_1RC0LE_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC0LE_0RE0LD_1RB0LF_1RA1RF_1LC0RE_---1RF") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3718_05 : ~halts (TM_from_str "1RB1LG_0LC1LB_1RE0LD_1LA1LD_0RF0RC_1LG0RE_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC1RB_1LE0RD_1RA1RD_0LF0LC_1RG0LE_1LC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3718_06 : ~halts (TM_from_str "1RB1LG_0LC1RB_1RE1RD_0RB1LE_1LD1LF_1RA0LG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC1LB_1LE1LD_0LB1RE_1RD1RF_1LA0RG_---0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3718_07 : ~halts (TM_from_str "1RB1LG_0LC1RD_1RD1LC_1LA0RE_1LF0RB_1RC---_0LA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC1LD_1LD1RC_1RA0LE_1RF0LB_1LC---_0RA1RF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3718_08 : ~halts (TM_from_str "1RB1LG_0LC1RF_0LD1LC_0LE0LG_1LF---_1RA0RA_0LA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC1LF_0RD1RC_0RE0RG_1RF---_1LA0LA_0RA0LB") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3718_09 : ~halts (TM_from_str "1RB1LG_0RC---_1LD0LE_1LE0LG_0RF1RE_1RC1RB_0LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC---_1RD0RE_1RE0RG_0LF1LE_1LC1LB_0RA0RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3718_10 : ~halts (TM_from_str "1RB1LG_0RC0LD_1LD1RE_1LB0LA_0RF0RD_1LD1LF_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0RD_1RD1LE_1RB0RA_0LF0LD_1RD1RF_0LB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3718_11 : ~halts (TM_from_str "1RB1LG_0RC0RE_0RD---_1LE0RA_1LF0LE_1LG0LF_1RD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0LE_0LD---_1RE0LA_1RF0RE_1RG0RF_1LD0RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3718_12 : ~halts (TM_from_str "1RB1LG_0RC1LF_0RD0LA_1LE0RB_1LA1LD_0LE1LB_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1RF_0LD0RA_1RE0LB_1RA1RD_0RE1RB_---1RE") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3718_13 : ~halts (TM_from_str "1RB1LG_1LC0LA_0LD0LC_1LE1RD_1RF1LB_---0RD_0LE1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0RA_0RD0RC_1RE1LD_1LF1RB_---0LD_0RE1RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3718_14 : ~halts (TM_from_str "1RB1LG_1LC0LA_1RD0LD_1LE0RF_1RF0LB_0RC0RE_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0RA_1LD0RD_1RE0LF_1LF0RB_0LC0LE_1RB---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3718_15 : ~halts (TM_from_str "1RB1LG_1LC0LD_0RE1LA_1RC1RE_1LF1RD_1LB0LB_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0RD_0LE1RA_1LC1LE_1RF1LD_1RB0RB_---0LE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3718_16 : ~halts (TM_from_str "1RB1LG_1LC0LF_1RA0LD_0LE0RF_1RA0LA_1LB0RC_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0RF_1LA0RD_0RE0LF_1LA0RA_1RB0LC_---0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3718_17 : ~halts (TM_from_str "1RB1LG_1LC0RE_0LF1LD_1RB1LC_1LA1RD_1RA0LA_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LE_0RF1RD_1LB1RC_1RA1LD_1LA0RA_---0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3718_18 : ~halts (TM_from_str "1RB1LG_1LC0RF_---0LD_0LE1LA_1RF0LE_1LD1RF_1LC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LF_---0RD_0RE1RA_1LF0RE_1RD1LF_1RC0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3718_19 : ~halts (TM_from_str "1RB1LG_1LC0RF_---1LD_0RE0RG_0LF0LD_1LA1RB_0LC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LF_---1RD_0LE0LG_0RF0RD_1RA1LB_0RC0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3718_20 : ~halts (TM_from_str "1RB1LG_1LC0RF_0LD1LB_1LE0LD_1LA0RC_0RA0RE_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LF_0RD1RB_1RE0RD_1RA0LC_0LA0LE_0RF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3718_21 : ~halts (TM_from_str "1RB1LG_1LC0RG_1RD1LB_---1LE_1LF0LF_1LG0LD_1LA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LG_1LD1RB_---1RE_1RF0RF_1RG0RD_1RA0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3718_22 : ~halts (TM_from_str "1RB1LG_1RC0RE_1LD0RB_1LB0LE_1LA1LF_0LC---_1LD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0LE_1RD0LB_1RB0RE_1RA1RF_0RC---_1RD0LE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3718_23 : ~halts (TM_from_str "1RB1LG_1RC1LD_0RD0LE_1RE0LB_1LF0RC_1LA1LE_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1RD_0LD0RE_1LE0RB_1RF0LC_1RA1RE_0RE---") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3718_24 : ~halts (TM_from_str "1RB1LG_1RC1RD_0LD1LC_1RE0LC_0RF---_0RA1RF_1RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1LD_0RD1RC_1LE0RC_0LF---_0LA1LF_1LA0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
