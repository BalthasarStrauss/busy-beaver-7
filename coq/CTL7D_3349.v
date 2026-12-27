(* CTL7D_3349.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3349) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3349_00 : ~halts (TM_from_str "1RB0LD_0RC0RC_1LB1RD_1RE0LG_1LF1RB_0LA1LF_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LC_1RB1LD_1LE0RG_1RF1LB_0RA1RF_---0LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3349_01 : ~halts (TM_from_str "1RB0LD_0RC0RE_1LD---_1LA1RF_1RB0RF_0LG0LD_0LA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LE_1RD---_1RA1LF_1LB0LF_0RG0RD_0RA0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3349_02 : ~halts (TM_from_str "1RB0LD_0RC0RE_1LD0RF_1LA0LA_0RF0LA_1RG1LA_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LE_1RD0LF_1RA0RA_0LF0RA_1LG1RA_0RD---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3349_03 : ~halts (TM_from_str "1RB0LD_0RC0RE_1LD1RB_1LA0LA_0RF0LA_0RG1LA_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LE_1RD1LB_1RA0RA_0LF0RA_0LG1RA_0LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3349_04 : ~halts (TM_from_str "1RB0LD_0RC0RE_1LD1RB_1LA0LA_1RF0LA_1RG0RE_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LE_1RD1LB_1RA0RA_1LF0RA_1LG0LE_0LC---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3349_05 : ~halts (TM_from_str "1RB0LD_0RC0RE_1LD1RB_1LA0LA_1RF0LA_1RG1LC_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LE_1RD1LB_1RA0RA_1LF0RA_1LG1RC_1RF---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3349_06 : ~halts (TM_from_str "1RB0LD_0RC0RE_1LD1RD_1RE0LG_1LF1LB_0LA1LF_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LE_1RD1LD_1LE0RG_1RF1RB_0RA1RF_---0LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3349_07 : ~halts (TM_from_str "1RB0LD_0RC0RE_1LD1RF_1LA0LA_1RB0LE_1RG0RD_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LE_1RD1LF_1RA0RA_1LB0RE_1LG0LD_1RF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3349_08 : ~halts (TM_from_str "1RB0LD_0RC0RE_1LD1RF_1LA0LA_1RB0LE_1RG0RE_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LE_1RD1LF_1RA0RA_1LB0RE_1LG0LE_1RF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3349_09 : ~halts (TM_from_str "1RB0LD_0RC0RF_0RD0RA_1LE0LE_1LA0LD_1LC1RG_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LF_0LD0LA_1RE0RE_1RA0RD_1RC1LG_1LC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3349_10 : ~halts (TM_from_str "1RB0LD_0RC1LB_1LD1RE_1LA0LA_0RG0RF_1RB1LG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1RB_1RD1LE_1RA0RA_0LG0LF_1LB1RG_0LD---") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3349_11 : ~halts (TM_from_str "1RB0LD_0RC1LF_1RD1LD_0RE1LG_1LA1RD_1RD1LF_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1RF_1LD1RD_0LE1RG_1RA1LD_1LD1RF_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3349_12 : ~halts (TM_from_str "1RB0LD_0RC1LF_1RD1RD_0RE1LG_1LA0LB_0LA1LF_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1RF_1LD1LD_0LE1RG_1RA0RB_0RA1RF_---0LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3349_13 : ~halts (TM_from_str "1RB0LD_0RC1RA_1LD0RA_0LE1LF_1LB1LD_---0LG_1RD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LA_1RD0LA_0RE1RF_1RB1RD_---0RG_1LD1RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3349_14 : ~halts (TM_from_str "1RB0LD_0RC1RB_1LD1RC_1LE1LF_---1RD_0LG1LA_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LB_1RD1LC_1RE1RF_---1LD_0RG1RA_1RA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3349_15 : ~halts (TM_from_str "1RB0LD_0RC1RE_1LD1RF_1LA0LA_1LE0LC_0RG---_0LG1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LE_1RD1LF_1RA0RA_1RE0RC_0LG---_0RG1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3349_16 : ~halts (TM_from_str "1RB0LD_0RC1RG_1RD1RB_1RE1LF_1LD---_0LA0LF_1LB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LG_1LD1LB_1LE1RF_1RD---_0RA0RF_1RB0LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3349_17 : ~halts (TM_from_str "1RB0LD_1LC---_0RD1RC_1LE0LE_1RF1RG_0RA1LD_0LA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC---_0LD1LC_1RE0RE_1LF1LG_0LA1RD_0RA1LA") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3349_18 : ~halts (TM_from_str "1RB0LD_1LC0LA_1LD0LC_1LE0LB_1RF0RG_1LC1RE_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0RA_1RD0RC_1RE0RB_1LF0LG_1RC1LE_1LE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3349_19 : ~halts (TM_from_str "1RB0LD_1LC0RA_---1LD_1LE1LD_0RF0LG_0LB1RF_1LC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LA_---1RD_1RE1RD_0LF0RG_0RB1LF_1RC0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3349_20 : ~halts (TM_from_str "1RB0LD_1LC0RA_1LE0RD_1LA0RB_1LF---_0LG0LB_1RD1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LA_1RE0LD_1RA0LB_1RF---_0RG0RB_1LD1LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3349_21 : ~halts (TM_from_str "1RB0LD_1LC0RF_1RE1LD_0LC0LA_1LE1RB_1RG1RE_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LF_1LE1RD_0RC0RA_1RE1LB_1LG1LE_0RE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3349_22 : ~halts (TM_from_str "1RB0LD_1LC1RB_---1LD_1LE1LG_0LF0LE_1RF0RA_0LC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1LB_---1RD_1RE1RG_0RF0RE_1LF0LA_0RC0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3349_23 : ~halts (TM_from_str "1RB0LD_1LC1RB_1LE1LA_1RF1RE_1LF1LG_0RA0LC_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1LB_1RE1RA_1LF1LE_1RF1RG_0LA0RC_---1RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3349_24 : ~halts (TM_from_str "1RB0LD_1LC1RF_0RG1LD_1RC0LE_1LF0LC_0RA0LC_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1LF_0LG1RD_1LC0RE_1RF0RC_0LA0RC_0RF---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
