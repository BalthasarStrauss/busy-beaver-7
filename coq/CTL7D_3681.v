(* CTL7D_3681.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3681) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3681_00 : ~halts (TM_from_str "1RB1LG_1LC0RE_0LF1LD_1RB1LC_1LA1RD_1RD0LA_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LE_0RF1RD_1LB1RC_1RA1LD_1LD0RA_---0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3681_01 : ~halts (TM_from_str "1RB1LG_1LC0RE_0LF1LD_1RB1LC_1RB1RD_1RA0LA_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LE_0RF1RD_1LB1RC_1LB1LD_1LA0RA_---0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3681_02 : ~halts (TM_from_str "1RB1LG_1LC0RF_---1LD_1LE0LA_1LA1RE_0RE1RB_1LC1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LF_---1RD_1RE0RA_1RA1LE_0LE1LB_1RC1RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3681_03 : ~halts (TM_from_str "1RB1LG_1LC1RD_0LD1LC_1RE0LA_0RF0RB_---1RA_1LD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LD_0RD1RC_1LE0RA_0LF0LB_---1LA_1RD0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3681_04 : ~halts (TM_from_str "1RB1LG_1LC1RE_0RG1LD_0LE0LC_1RF0LD_1RA---_0RE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LE_0LG1RD_0RE0RC_1LF0RD_1LA---_0LE1LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3681_05 : ~halts (TM_from_str "1RB1LG_1LC1RF_---0LD_1RE1LA_1LF0LE_1RG1RC_0RE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LF_---0RD_1LE1RA_1RF0RE_1LG1LC_0LE0LA") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3681_06 : ~halts (TM_from_str "1RB1LG_1LC1RF_1LD0LC_1RE1LD_0RF1LE_1RA0LD_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LF_1RD0RC_1LE1RD_0LF1RE_1LA0RD_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3681_07 : ~halts (TM_from_str "1RB1LG_1RC---_1LD0RG_1RD0RE_1LF0RC_0LA0LE_0RF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC---_1RD0LG_1LD0LE_1RF0LC_0RA0RE_0LF0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3681_08 : ~halts (TM_from_str "1RB1LG_1RC---_1RD0LA_1RE0RB_1LF0LG_1RG0LE_0LF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC---_1LD0RA_1LE0LB_1RF0RG_1LG0RE_0RF0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3681_09 : ~halts (TM_from_str "1RB1LG_1RC1LB_0RD1RC_0RE1RA_1LF---_1LF0LA_0LB1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1RB_0LD1LC_0LE1LA_1RF---_1RF0RA_0RB1LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3681_10 : ~halts (TM_from_str "1RB1LG_1RC1LC_0LD1RF_---0LE_1LG1LB_1LA0RB_0LF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1RC_0RD1LF_---0RE_1RG1RB_1RA0LB_0RF0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3681_11 : ~halts (TM_from_str "1RB1LG_1RC1RB_1LD0RE_1LF1LE_1LA0RF_1RE0LD_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1LB_1RD0LE_1RF1RE_1RA0LF_1LE0RD_0RC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3681_12 : ~halts (TM_from_str "1RB1LG_1RC1RD_1RD---_0RE1RB_1RF0RG_1LA1LA_1LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1LD_1LD---_0LE1LB_1LF0LG_1RA1RA_1RA0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3681_13 : ~halts (TM_from_str "1RB1LG_1RC1RF_1LD1RA_1LA1LE_---1LA_1LC0LG_1LF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1LF_1RD1LA_1RA1RE_---1RA_1RC0RG_1RF0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3681_14 : ~halts (TM_from_str "1RB1RA_0LC1LF_1RC0RD_1LE---_0LB1RE_0LG0RA_1LB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RC1RF_1LC0LD_1RE---_0RB1LE_0RG0LA_1RB0RE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3681_15 : ~halts (TM_from_str "1RB1RA_0LC1RE_1RB1LD_1LC0LC_0RF1LA_---1RG_1LC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RC1LE_1LB1RD_1RC0RC_0LF1RA_---1LG_1RC0RA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3681_16 : ~halts (TM_from_str "1RB1RA_0LC1RE_1RB1LD_1LC0LC_0RF1RA_---1RG_0RC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RC1LE_1LB1RD_1RC0RC_0LF1LA_---1LG_0LC0RE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3681_17 : ~halts (TM_from_str "1RB1RA_0RC0LD_1RD1RE_1LB1LF_1LA0RG_0LB1LD_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0RD_1LD1LE_1RB1RF_1RA0LG_0RB1RD_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3681_18 : ~halts (TM_from_str "1RB1RA_0RC0LF_1LD0RE_1RE0LB_0LA1LE_1LG0RF_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0RF_1RD0LE_1LE0RB_0RA1RE_1RG0LF_0RD---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3681_19 : ~halts (TM_from_str "1RB1RA_0RC0LG_1RD0RD_1RE1RA_1LF---_0LB1LG_1RB1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0RG_1LD0LD_1LE1LA_1RF---_0RB1RG_1LB1RF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3681_20 : ~halts (TM_from_str "1RB1RA_0RC1RG_0RD1LF_0RE1RA_1LE1LB_1LC0LE_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC1LG_0LD1RF_0LE1LA_1RE1RB_1RC0RE_---0RF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3681_21 : ~halts (TM_from_str "1RB1RA_0RC1RG_1LD---_0LE0RC_1LF0LD_1LA1RF_1LE0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC1LG_1RD---_0RE0LC_1RF0RD_1RA1LF_1RE0LF") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3681_22 : ~halts (TM_from_str "1RB1RA_1LC0LD_1LD1RC_1RF0LE_0RC0LB_1RG0RA_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0RD_1RD1LC_1LF0RE_0LC0RB_1LG0LA_1LD---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3681_23 : ~halts (TM_from_str "1RB1RA_1LC0RC_1LF0RD_1LG0LE_1LB0LF_0RA1LD_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LC_1RF0LD_1RG0RE_1RB0RF_0LA1RD_1RB---") (RWL_mod_FAR 40000 20000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3681_24 : ~halts (TM_from_str "1RB1RA_1LC0RD_1RF0LD_0RE0LC_0LB0LD_1LA0RG_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LD_1LF0RD_0LE0RC_0RB0RD_1RA0LG_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
