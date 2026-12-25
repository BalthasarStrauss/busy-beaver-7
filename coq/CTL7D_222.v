(* CTL7D_222.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 222) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_222_00 : ~halts (TM_from_str "1RB---_1RC1RG_1LD0RA_0LF1RE_0RD0RD_0LG1LF_0RB1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LG_1RD0LA_0RF1LE_0LD0LD_0RG1RF_0LB1RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_222_01 : ~halts (TM_from_str "1RB---_1RC1RG_1LD0RA_0LF1RE_1LD0RD_0LG1LF_0RB1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LG_1RD0LA_0RF1LE_1RD0LD_0RG1RF_0LB1RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_222_02 : ~halts (TM_from_str "1RB---_1RC1RG_1LD0RA_0RG0LE_0RC0LF_0LE1LG_0LF1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LG_1RD0LA_0LG0RE_0LC0RF_0RE1RG_0RF1LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_222_03 : ~halts (TM_from_str "1RB---_1RC1RG_1LD0RA_1LE0LE_1RF0LD_1LB0RE_1RE1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LG_1RD0LA_1RE0RE_1LF0RD_1RB0LE_1LE1LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_222_04 : ~halts (TM_from_str "1RB---_1RC1RG_1LD0RB_0LF0LE_1LC1LD_1RG0LA_0RC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LG_1RD0LB_0RF0RE_1RC1RD_1LG0RA_0LC0RC") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_222_05 : ~halts (TM_from_str "1RB---_1RC1RG_1LD1LE_1LF0LC_1LC0RB_1RG0LA_0RC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LG_1RD1RE_1RF0RC_1RC0LB_1LG0RA_0LC0LE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_222_06 : ~halts (TM_from_str "1RB---_1RC1RG_1LD1RC_0RG0LE_0LF1LF_1RF0LC_0RB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LG_1RD1LC_0LG0RE_0RF1RF_1LF0RC_0LB0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_222_07 : ~halts (TM_from_str "1RB---_1RC1RG_1RD0LG_1RE0RE_1RF1RA_1LC0LF_1RC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LG_1LD0RG_1LE0LE_1LF1LA_1RC0RF_1LC0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_222_08 : ~halts (TM_from_str "1RB---_1RC1RG_1RD1RG_1LE0LE_0RA0LF_0LE0LG_1RA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LG_1LD1LG_1RE0RE_0LA0RF_0RE0RG_1LA0LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_222_09 : ~halts (TM_from_str "1RB0LA_0LB0RC_1LD1RC_0LE0RE_1LF0LG_1RC0LA_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0RB0LC_1RD1LC_0RE0LE_1RF0RG_1LC0RA_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_222_10 : ~halts (TM_from_str "1RB0LA_0LB1LC_1LD0RA_0RE0LA_1RC1RF_1RC1RG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0RB1RC_1RD0LA_0LE0RA_1LC1LF_1LC1LG_0LD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_222_11 : ~halts (TM_from_str "1RB0LA_0LC---_0LF1RD_1RE0RE_1LC1RA_1RA0LG_1LF0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0RC---_0RF1LD_1LE0LE_1RC1LA_1LA0RG_1RF0RF") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_222_12 : ~halts (TM_from_str "1RB0LA_0LC---_0LF1RD_1RE0RE_1LC1RA_1RA0LG_1LF0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0RC---_0RF1LD_1LE0LE_1RC1LA_1LA0RG_1RF0LB") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_222_13 : ~halts (TM_from_str "1RB0LA_0LC0LE_0RF1LD_1LA0LG_1RC0LE_1RF1RA_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0RC0RE_0LF1RD_1RA0RG_1LC0RE_1LF1LA_---0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_222_14 : ~halts (TM_from_str "1RB0LA_0LC0RB_0RD1LC_1RF0RE_1LA0LG_1LE0RD_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0RC0LB_0LD1RC_1LF0LE_1RA0RG_1RE0LD_1RE---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_222_15 : ~halts (TM_from_str "1RB0LA_0LC0RB_1RD1LC_1RA0RE_1RF0RG_1RC---_1LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0RC0LB_1LD1RC_1LA0LE_1LF0LG_1LC---_1RG1LA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_222_16 : ~halts (TM_from_str "1RB0LA_0LC0RC_---1RD_1RE0RG_0LF0RG_1LG1LF_1RB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0RC0LC_---1LD_1LE0LG_0RF0LG_1RG1RF_1LB1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_222_17 : ~halts (TM_from_str "1RB0LA_0LC0RC_0RE0LD_1LA0LB_1RF0LB_1RD0RG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0RC0LC_0LE0RD_1RA0RB_1LF0RB_1LD0LG_0RC---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_222_18 : ~halts (TM_from_str "1RB0LA_0LC0RC_0RE0LD_1LA0LB_1RF0LB_1RD0RG_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0RC0LC_0LE0RD_1RA0RB_1LF0RB_1LD0LG_1LF---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_222_19 : ~halts (TM_from_str "1RB0LA_0LC0RC_0RE0LD_1LA0LB_1RF0LE_1RD0RG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0RC0LC_0LE0RD_1RA0RB_1LF0RE_1LD0LG_0RC---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_222_20 : ~halts (TM_from_str "1RB0LA_0LC0RC_0RE0LD_1LA0LB_1RF0LE_1RD0RG_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0RC0LC_0LE0RD_1RA0RB_1LF0RE_1LD0LG_1LF---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_222_21 : ~halts (TM_from_str "1RB0LA_0LC0RC_0RE0LD_1LA0LB_1RF0LG_1RD0RG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0RC0LC_0LE0RD_1RA0RB_1LF0RG_1LD0LG_0RC---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_222_22 : ~halts (TM_from_str "1RB0LA_0LC0RC_0RE0LD_1LA0LB_1RF0LG_1RD0RG_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0RC0LC_0LE0RD_1RA0RB_1LF0RG_1LD0LG_1LF---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_222_23 : ~halts (TM_from_str "1RB0LA_0LC0RC_1RD1LA_1RE0RA_0LF1LC_---0LG_1LD1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0RC0LC_1LD1RA_1LE0LA_0RF1RC_---0RG_1RD1RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_222_24 : ~halts (TM_from_str "1RB0LA_0LC0RC_1RE0LD_1LA0LB_0LF1RD_1RD0RG_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0RC0LC_1LE0RD_1RA0RB_0RF1LD_1LD0LG_1LF---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
