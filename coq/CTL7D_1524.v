(* CTL7D_1524.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1524) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1524_00 : ~halts (TM_from_str "1RB0RE_0RC1RF_1LD1RG_1LE0LD_1LA1LD_1RC0RB_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC1LF_1RD1LG_1RE0RD_1RA1RD_1LC0LB_---1LF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1524_01 : ~halts (TM_from_str "1RB0RE_0RC1RG_1LD0LC_0LE0LC_1RF1LF_1RA0LF_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC1LG_1RD0RC_0RE0RC_1LF1RF_1LA0RF_0LA---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1524_02 : ~halts (TM_from_str "1RB0RE_1LC---_1RC1LD_1RA0LG_1RA0RF_1LB0LG_1LD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC---_1LC1RD_1LA0RG_1LA0LF_1RB0RG_1RD0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1524_03 : ~halts (TM_from_str "1RB0RE_1LC0LA_1LD0LD_1RA0LC_1RF0RG_0LF1RA_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RA_1RD0RD_1LA0RC_1LF0LG_0RF1LA_---1LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1524_04 : ~halts (TM_from_str "1RB0RE_1LC0LD_0RA1LD_1LB0RG_1RA0LF_1LG---_1LE1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RD_0LA1RD_1RB0LG_1LA0RF_1RG---_1RE1LC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1524_05 : ~halts (TM_from_str "1RB0RE_1LC0LG_0LF1LD_1LE0LC_1RA0LD_---1LG_1RF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RG_0RF1RD_1RE0RC_1LA0RD_---1RG_1LF1LA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1524_06 : ~halts (TM_from_str "1RB0RE_1LC0RA_0LD0LB_1LE1RF_1RD0LC_1RD0RG_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LA_0RD0RB_1RE1LF_1LD0RC_1LD0LG_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1524_07 : ~halts (TM_from_str "1RB0RE_1LC0RA_0LD1LC_1RE0LF_1RA0RC_0LG0LD_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LA_0RD1RC_1LE0RF_1LA0LC_0RG0RD_---1LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1524_08 : ~halts (TM_from_str "1RB0RE_1LC0RA_1LD1LC_1RB1LF_0LG0LC_0RE0LG_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LA_1RD1RC_1LB1RF_0RG0RC_0LE0RG_1RA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1524_09 : ~halts (TM_from_str "1RB0RE_1LC0RC_---1RD_1RG1LA_0LF1LE_1RD0LD_1LE1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LC_---1LD_1LG1RA_0RF1RE_1LD0RD_1RE1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1524_10 : ~halts (TM_from_str "1RB0RE_1LC0RC_1LA0LD_0RE1LB_1RF0LC_0LD1RG_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LC_1RA0RD_0LE1RB_1LF0RC_0RD1LG_1LE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1524_11 : ~halts (TM_from_str "1RB0RE_1LC0RC_1LD1LB_1RA0LG_1RD1RF_---0RD_0RE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LC_1RD1RB_1LA0RG_1LD1LF_---0LD_0LE0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1524_12 : ~halts (TM_from_str "1RB0RE_1LC0RD_0RG0LD_0LE0LC_1RF1RG_0RA---_1RB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LD_0LG0RD_0RE0RC_1LF1LG_0LA---_1LB1LG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1524_13 : ~halts (TM_from_str "1RB0RE_1LC0RE_---0LD_1LE0LF_1RA0LB_1LD1LG_1LF0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LE_---0RD_1RE0RF_1LA0RB_1RD1RG_1RF0RF") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1524_14 : ~halts (TM_from_str "1RB0RE_1LC1LA_1RB0LD_1RA0LC_0LF1RF_1RG---_1RD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RA_1LB0RD_1LA0RC_0RF1LF_1LG---_1LD0LC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1524_15 : ~halts (TM_from_str "1RB0RE_1LC1LB_1RA0LD_0LB1LB_0RF1RA_1RA1RG_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RB_1LA0RD_0RB1RB_0LF1LA_1LA1LG_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1524_16 : ~halts (TM_from_str "1RB0RE_1LC1LC_1LD1LB_1RA0LG_---1RF_1RD0RD_0RF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RC_1RD1RB_1LA0RG_---1LF_1LD0LD_0LF0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1524_17 : ~halts (TM_from_str "1RB0RE_1LC1LF_0LD0LB_0RE---_1RA1RG_1LB0RB_0RB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RF_0RD0RB_0LE---_1LA1LG_1RB0LB_0LB1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1524_18 : ~halts (TM_from_str "1RB0RE_1LC1LF_0LD0LB_0RE1RB_1RA0LB_0LG0LA_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RF_0RD0RB_0LE1LB_1LA0RB_0RG0RA_---0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1524_19 : ~halts (TM_from_str "1RB0RE_1LC1RB_0LF1LD_0LE0LA_0LC1LD_0RG0RB_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LB_0RF1RD_0RE0RA_0RC1RD_0LG0LB_1LF---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1524_20 : ~halts (TM_from_str "1RB0RE_1LC1RB_1RA1LD_0LB0LC_0RF0RG_---1LC_1LG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LB_1LA1RD_0RB0RC_0LF0LG_---1RC_1RG0LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1524_21 : ~halts (TM_from_str "1RB0RE_1LC1RB_1RA1LD_1LB0LC_1LG0RF_---0RC_1LG1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LB_1LA1RD_1RB0RC_1RG0LF_---0LC_1RG1RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1524_22 : ~halts (TM_from_str "1RB0RE_1LC1RF_1LE0LD_1LC0LD_1RA1LE_0RE1RG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LF_1RE0RD_1RC0RD_1LA1RE_0LE1LG_0LD---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1524_23 : ~halts (TM_from_str "1RB0RE_1LC1RF_1LE0LD_1LC0RG_1RA0LC_1RD1RD_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LF_1RE0RD_1RC0LG_1LA0RC_1LD1LD_0LC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1524_24 : ~halts (TM_from_str "1RB0RE_1LC1RG_1LD1LC_0RA0LB_---1RF_1RA1LF_0RB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LG_1RD1RC_0LA0RB_---1LF_1LA1RF_0LB0RG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
