(* CTL7D_3603.v — 20 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3603) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3603_00 : ~halts (TM_from_str "1RB1RG_0RC1RF_1LD1LD_1LE0LC_1LA0LD_1RA0RA_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC1LF_1RD1RD_1RE0RC_1RA0RD_1LA0LA_0LE---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3603_01 : ~halts (TM_from_str "1RB1RG_1LB0LC_1RD1LC_0RE0RF_---1RA_0LB1RB_0RF0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RB0RC_1LD1RC_0LE0LF_---1LA_0RB1LB_0LF0LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3603_02 : ~halts (TM_from_str "1RB1RG_1LC0LC_1LD0LD_1RE0LE_1LF1LA_---1LC_1LE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RC_1RD0RD_1LE0RE_1RF1RA_---1RC_1RE0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3603_03 : ~halts (TM_from_str "1RB1RG_1LC0LC_1RD0LB_0RF0RE_1RC---_1RA1LC_1RF0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RC_1LD0RB_0LF0LE_1LC---_1LA1RC_1LF0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3603_04 : ~halts (TM_from_str "1RB1RG_1LC0LE_1LF0LD_1RA0LC_---0RD_1RE0LC_1RB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RE_1RF0RD_1LA0RC_---0LD_1LE0RC_1LB0LE") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3603_05 : ~halts (TM_from_str "1RB1RG_1LC0LF_1LE1RD_1RA0RC_0RB0LE_1LA0RA_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RF_1RE1LD_1LA0LC_0LB0RE_1RA0LA_---1LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3603_06 : ~halts (TM_from_str "1RB1RG_1LC0RA_---0LD_0LE1LG_1LA1RF_1RB0LG_1LF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LA_---0RD_0RE1RG_1RA1LF_1LB0RG_1RF0RB") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3603_07 : ~halts (TM_from_str "1RB1RG_1LC0RC_1RE0LD_0LC0LB_0RF0LE_1RA0LC_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LC_1LE0RD_0RC0RB_0LF0RE_1LA0RC_0RB---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3603_08 : ~halts (TM_from_str "1RB1RG_1LC0RD_1RG1LD_0RE0LC_1LE0LF_1LC---_1RA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LD_1LG1RD_0LE0RC_1RE0RF_1RC---_1LA0LA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3603_09 : ~halts (TM_from_str "1RB1RG_1LC0RE_1LE1LD_0LC1LC_1LF0LC_1RA---_1LB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LE_1RE1RD_0RC1RC_1RF0RC_1LA---_1RB0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3603_10 : ~halts (TM_from_str "1RB1RG_1LC1LE_0RD1LD_1LA0RA_---1LF_1LB0LF_1RG0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RE_0LD1RD_1RA0LA_---1RF_1RB0RF_1LG0LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3603_11 : ~halts (TM_from_str "1RB1RG_1LC1LG_---1LD_0RE1RE_1LF1RD_0LA1LB_0LD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RG_---1RD_0LE1LE_1RF1LD_0RA1RB_0RD0RF") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3603_12 : ~halts (TM_from_str "1RB1RG_1LC1RA_1LD0LD_1RE0LC_0RF0RC_1RA1RC_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LA_1RD0RD_1LE0RC_0LF0LC_1LA1LC_0LE---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3603_13 : ~halts (TM_from_str "1RB1RG_1LC1RA_1RD0LC_1LE0LF_0LB0LE_0RB1RF_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LA_1LD0RC_1RE0RF_0RB0RE_0LB1LF_1LD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3603_14 : ~halts (TM_from_str "1RB1RG_1LC1RE_1LD0LC_0LE0LD_0RF1RA_1RF0RB_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LE_1RD0RC_0RE0RD_0LF1LA_1LF0LB_---1RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3603_15 : ~halts (TM_from_str "1RB1RG_1RC---_1LD1RF_0LE0LD_1RE1LC_1LD0RA_0RC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC---_1RD1LF_0RE0RD_1LE1RC_1RD0LA_0LC0LD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3603_16 : ~halts (TM_from_str "1RB1RG_1RC---_1RD0LG_1LE1LD_0RA1LF_1RG0LF_1LC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC---_1LD0RG_1RE1RD_0LA1RF_1LG0RF_1RC0LE") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3603_17 : ~halts (TM_from_str "1RB1RG_1RC0RD_0RD1RA_1LE0LF_0LF0LD_0RB1LE_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LD_0LD1LA_1RE0RF_0RF0RD_0LB1RE_1RE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3603_18 : ~halts (TM_from_str "1RB1RG_1RC1RB_1RD0RA_1LE0LD_1RC1LF_1LA0RG_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1LB_1LD0LA_1RE0RD_1LC1RF_1RA0LG_---1RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3603_19 : ~halts (TM_from_str "1RB1RG_1RC1RD_1RD1RC_1LE0RA_1RF0LF_1LC0LE_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1LD_1LD1LC_1RE0LA_1LF0RF_1RC0RE_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
