(* CTL7D_088.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 88) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_088_00 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LA1LC_1RG0RE_1LA1RE_1RF1LC_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LD_1RA1RC_1LG0LE_1RA1LE_1LF1RC_1LF---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_088_01 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LA1LC_1RG0RE_1LA1RE_1RF1LC_1RG---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LD_1RA1RC_1LG0LE_1RA1LE_1LF1RC_1LG---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_088_02 : ~halts (TM_from_str "1RB0LF_1LC1RB_0LE1RD_1LG0RC_1LF---_0RA0LD_1LA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LB_0RE1LD_1RG0LC_1RF---_0LA0RD_1RA1RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_088_03 : ~halts (TM_from_str "1RB0LF_1LC1RB_0LE1RD_1LG0RC_1LF---_1RA0LD_1LA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LB_0RE1LD_1RG0LC_1RF---_1LA0RD_1RA1RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_088_04 : ~halts (TM_from_str "1RB0LF_1LC1RB_0LG0LD_1RA1RE_1RF1LE_0LA0RB_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LB_0RG0RD_1LA1LE_1LF1RE_0RA0LB_---0RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_088_05 : ~halts (TM_from_str "1RB0LF_1LC1RB_0LG0LD_1RA1RE_1RF1LE_1LA0RB_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LB_0RG0RD_1LA1LE_1LF1RE_1RA0LB_---0RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_088_06 : ~halts (TM_from_str "1RB0LF_1LC1RB_0LG0LD_1RA1RE_1RF1LE_1RD0RB_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LB_0RG0RD_1LA1LE_1LF1RE_1LD0LB_---0RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_088_07 : ~halts (TM_from_str "1RB0LF_1RC1RA_1LD0RD_0RE1LD_0LG1LA_0RB1LA_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LA_1RD0LD_0LE1RD_0RG1RA_0LB1RA_0RA---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_088_08 : ~halts (TM_from_str "1RB0LF_1RC1RA_1LD0RD_0RE1LD_0LG1LA_0RB1LA_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LA_1RD0LD_0LE1RD_0RG1RA_0LB1RA_0RB---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_088_09 : ~halts (TM_from_str "1RB0LF_1RC1RA_1LD0RD_0RE1LD_0LG1LA_0RB1LA_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LA_1RD0LD_0LE1RD_0RG1RA_0LB1RA_0RC---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_088_10 : ~halts (TM_from_str "1RB0LF_1RC1RA_1LD0RD_0RE1LD_0LG1LA_0RB1LA_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LA_1RD0LD_0LE1RD_0RG1RA_0LB1RA_0RD---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_088_11 : ~halts (TM_from_str "1RB0LF_1RC1RA_1LD0RD_0RE1LD_0LG1LA_0RB1LA_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LA_1RD0LD_0LE1RD_0RG1RA_0LB1RA_0RF---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_088_12 : ~halts (TM_from_str "1RB0LF_1RC1RA_1LD0RD_0RE1LD_0LG1LA_0RB1LA_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LA_1RD0LD_0LE1RD_0RG1RA_0LB1RA_0LA---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_088_13 : ~halts (TM_from_str "1RB0LF_1RC1RA_1LD0RD_0RE1LD_0LG1LA_0RB1LA_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LA_1RD0LD_0LE1RD_0RG1RA_0LB1RA_0LB---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_088_14 : ~halts (TM_from_str "1RB0LF_1RC1RA_1LD0RD_0RE1LD_0LG1LA_0RB1LA_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LA_1RD0LD_0LE1RD_0RG1RA_0LB1RA_0LC---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_088_15 : ~halts (TM_from_str "1RB0LF_1RC1RA_1LD0RD_0RE1LD_0LG1LA_0RB1LA_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LA_1RD0LD_0LE1RD_0RG1RA_0LB1RA_0LD---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_088_16 : ~halts (TM_from_str "1RB0LF_1RC1RA_1LD0RD_0RE1LD_0LG1LA_0RB1LA_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LA_1RD0LD_0LE1RD_0RG1RA_0LB1RA_0LE---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_088_17 : ~halts (TM_from_str "1RB0LF_1RC1RA_1LD0RD_0RE1LD_0LG1LA_0RB1LA_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LA_1RD0LD_0LE1RD_0RG1RA_0LB1RA_0LF---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_088_18 : ~halts (TM_from_str "1RB0LF_1RC1RA_1LD0RD_0RE1LD_0LG1LA_0RB1LA_0RG---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LA_1RD0LD_0LE1RD_0RG1RA_0LB1RA_0LG---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_088_19 : ~halts (TM_from_str "1RB0LF_1RC1RA_1LD0RD_0RE1LD_0LG1LA_0RB1LA_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LA_1RD0LD_0LE1RD_0RG1RA_0LB1RA_1RA---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_088_20 : ~halts (TM_from_str "1RB0LF_1RC1RA_1LD0RD_0RE1LD_0LG1LA_0RB1LA_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LA_1RD0LD_0LE1RD_0RG1RA_0LB1RA_1RB---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_088_21 : ~halts (TM_from_str "1RB0LF_1RC1RA_1LD0RD_0RE1LD_0LG1LA_0RB1LA_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LA_1RD0LD_0LE1RD_0RG1RA_0LB1RA_1RC---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_088_22 : ~halts (TM_from_str "1RB0LF_1RC1RA_1LD0RD_0RE1LD_0LG1LA_0RB1LA_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LA_1RD0LD_0LE1RD_0RG1RA_0LB1RA_1RD---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_088_23 : ~halts (TM_from_str "1RB0LF_1RC1RA_1LD0RD_0RE1LD_0LG1LA_0RB1LA_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LA_1RD0LD_0LE1RD_0RG1RA_0LB1RA_1RF---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_088_24 : ~halts (TM_from_str "1RB0LF_1RC1RA_1LD0RD_0RE1LD_0LG1LA_0RB1LA_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LA_1RD0LD_0LE1RD_0RG1RA_0LB1RA_1LA---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
