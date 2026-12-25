(* CTL7D_088.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 88) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_088_00 : ~halts (TM_from_str "1RB0RB_1RC0LE_1LD0RC_0RA1LE_1LG1LF_1LB---_0LD0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC0RE_1RD0LC_0LA1RE_1RG1RF_1RB---_0RD0LD") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_088_01 : ~halts (TM_from_str "1RB0RB_1RC0LE_1LD0RC_0RA1LE_1LG1LF_1LB---_0LD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC0RE_1RD0LC_0LA1RE_1RG1RF_1RB---_0RD1RA") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_088_02 : ~halts (TM_from_str "1RB0RB_1RC0LF_0LD1LF_1RE1LD_---0LC_1RG1LC_1RA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC0RF_0RD1RF_1LE1RD_---0RC_1LG1RC_1LA0LA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_088_03 : ~halts (TM_from_str "1RB0RB_1RC0RF_1LD0LA_---0LE_1LF1LE_1RB0LG_1RF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC0LF_1RD0RA_---0RE_1RF1RE_1LB0RG_1LF0RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_088_04 : ~halts (TM_from_str "1RB0RB_1RC0RF_1LD0RG_0RF1LE_1LC0LD_0LB1RA_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC0LF_1RD0LG_0LF1RE_1RC0RD_0RB1LA_---0RF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_088_05 : ~halts (TM_from_str "1RB0RB_1RC0RF_1RD1LE_0LE0RG_0RA1LF_0LD0LE_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC0LF_1LD1RE_0RE0LG_0LA1RF_0RD0RE_1LE---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_088_06 : ~halts (TM_from_str "1RB0RB_1RC1LD_0LB1LG_1RE1LC_---0RF_1RA0RA_0LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC1RD_0RB1RG_1LE1RC_---0LF_1LA0LA_0RD0LA") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_088_07 : ~halts (TM_from_str "1RB0RB_1RC1LE_0LD1RG_1LA1LD_1LB0LF_0RE0LD_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC1RE_0RD1LG_1RA1RD_1RB0RF_0LE0RD_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_088_08 : ~halts (TM_from_str "1RB0RB_1RC1LG_1LD1LE_0LA0LC_1LB1RF_---0RG_0RD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC1RG_1RD1RE_0RA0RC_1RB1LF_---0LG_0LD0RE") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_088_09 : ~halts (TM_from_str "1RB0RB_1RC1RF_1LD1LE_1RA0LC_0LD0LF_0RC1RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC1LF_1RD1RE_1LA0RC_0RD0RF_0LC1LG_1LA---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_088_10 : ~halts (TM_from_str "1RB0RC_0LA---_0RD0RE_1LE0LF_1RF0LD_1RG1LD_1RC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RA---_0LD0LE_1RE0RF_1LF0RD_1LG1RD_1LC1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_088_11 : ~halts (TM_from_str "1RB0RC_0LA0LE_1RD---_1RE0RA_1LF1LG_1LB0LB_0RB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RA0RE_1LD---_1LE0LA_1RF1RG_1RB0RB_0LB1LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_088_12 : ~halts (TM_from_str "1RB0RC_0LA1RE_0LD0RE_0RE1LC_1LF1RA_1LG---_1RB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RA1LE_0RD0LE_0LE1RC_1RF1LA_1RG---_1LB0RC") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_088_13 : ~halts (TM_from_str "1RB0RC_0LC---_1RE1LD_1RA0LG_1RF0LC_0RD1RF_1LE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC---_1LE1RD_1LA0RG_1LF0RC_0LD1LF_1RE1RG") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_088_14 : ~halts (TM_from_str "1RB0RC_0LC0LA_1RD1LB_1RE1LC_1LC1RF_0LB1RG_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC0RA_1LD1RB_1LE1RC_1RC1LF_0RB1LG_0LB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_088_15 : ~halts (TM_from_str "1RB0RC_0LC0LG_1RE1LD_0LB1LD_1RF---_0RG1RA_1LB1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC0RG_1LE1RD_0RB1RD_1LF---_0LG1LA_1RB1LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_088_16 : ~halts (TM_from_str "1RB0RC_0LC0RG_1LD1RC_0RF0LE_1LB0LA_1RE1RD_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC0LG_1RD1LC_0LF0RE_1RB0RA_1LE1LD_---1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_088_17 : ~halts (TM_from_str "1RB0RC_0LC1LB_1LD1LB_1LE0RF_1RD0LG_1RA1RF_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC1RB_1RD1RB_1RE0LF_1LD0RG_1LA1LF_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_088_18 : ~halts (TM_from_str "1RB0RC_0LC1LB_1LD1LB_1RE0RG_1RD1LF_---1LE_1RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC1RB_1RD1RB_1LE0LG_1LD1RF_---1RE_1LA1LG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_088_19 : ~halts (TM_from_str "1RB0RC_0LC1LB_1RE0LD_1LA0RD_0RF1RA_1RA0RG_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC1RB_1LE0RD_1RA0LD_0LF1LA_1LA0LG_---1LC") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_088_20 : ~halts (TM_from_str "1RB0RC_0LC1LB_1RE0LD_1LB1LC_0RA0RF_0LF1LG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC1RB_1LE0RD_1RB1RC_0LA0LF_0RF1RG_1LA---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_088_21 : ~halts (TM_from_str "1RB0RC_0LC1LF_1RE0LD_1LB0RD_0RA1RA_1LG0RD_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC1RF_1LE0RD_1RB0LD_0LA1LA_1RG0LD_1RC---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_088_22 : ~halts (TM_from_str "1RB0RC_0LC1RA_1RF0LD_1LE1RE_1LC1LA_---1RG_0RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC1LA_1LF0RD_1RE1LE_1RC1RA_---1LG_0LA1LD") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_088_23 : ~halts (TM_from_str "1RB0RC_0LC1RC_1RD0LB_1RE0RF_1LF---_0RG0LG_1RC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC1LC_1LD0RB_1LE0LF_1RF---_0LG0RG_1LC1RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_088_24 : ~halts (TM_from_str "1RB0RC_0LC1RD_0LG0RD_1LE1RA_1LF---_1RB0LC_0RD1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC1LD_0RG0LD_1RE1LA_1RF---_1LB0RC_0LD1RC") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
