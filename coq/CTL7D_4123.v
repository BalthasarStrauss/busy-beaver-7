(* CTL7D_4123.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4123) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4123_00 : ~halts (TM_from_str "1RB0LE_1LC1LA_---1LD_1LE1RD_1LF1LB_1RG0LF_1RG0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1RA_---1RD_1RE1LD_1RF1RB_1LG0RF_1LG0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4123_01 : ~halts (TM_from_str "1RB0LE_1LC1LB_0RD0LB_1RA1RE_0RF0LA_1RG1RD_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1RB_0LD0RB_1LA1LE_0LF0RA_1LG1LD_1LC---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4123_02 : ~halts (TM_from_str "1RB0LE_1LC1LD_1RA0LD_0LE0LG_1RE1RF_0RC---_1RC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1RD_1LA0RD_0RE0RG_1LE1LF_0LC---_1LC0RC") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4123_03 : ~halts (TM_from_str "1RB0LE_1LC1RE_---0LD_1RA0RF_1RB1RF_1LG0LB_1LD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LE_---0RD_1LA0LF_1LB1LF_1RG0RB_1RD0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4123_04 : ~halts (TM_from_str "1RB0LE_1LC1RF_0RA0LD_0LE1LD_1RC1LE_0RG1RA_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LF_0LA0RD_0RE1RD_1LC1RE_0LG1LA_1RC---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4123_05 : ~halts (TM_from_str "1RB0LE_1LC1RG_1RD1LD_1RA0LC_---1LF_0LG0LA_1RA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LG_1LD1RD_1LA0RC_---1RF_0RG0RA_1LA0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4123_06 : ~halts (TM_from_str "1RB0LE_1RC---_1LD0RA_1RF1LA_1RD0LA_1RC1RG_1RC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC---_1RD0LA_1LF1RA_1LD0RA_1LC1LG_1LC0LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4123_07 : ~halts (TM_from_str "1RB0LE_1RC0LC_1LD0RE_---1RE_1RA1LF_0LE1LG_1LB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0RC_1RD0LE_---1LE_1LA1RF_0RE1RG_1RB0RB") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4123_08 : ~halts (TM_from_str "1RB0LE_1RC0LE_1LD0RF_0LC0LA_0LB1RF_0RG---_1RB1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0RE_1RD0LF_0RC0RA_0RB1LF_0LG---_1LB1RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4123_09 : ~halts (TM_from_str "1RB0LE_1RC0LE_1LD0RF_1RA1LB_0LD0LB_0RD1RG_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0RE_1RD0LF_1LA1RB_0RD0RB_0LD1LG_1LC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4123_10 : ~halts (TM_from_str "1RB0LE_1RC0RA_0LD0RG_1RD1LE_1LA0LF_1LE0RD_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LA_0RD0LG_1LD1RE_1RA0RF_1RE0LD_1LA---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4123_11 : ~halts (TM_from_str "1RB0LE_1RC0RA_0LD1RA_0LE1LD_0RF1LF_0LA1LG_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LA_0RD1LA_0RE1RD_0LF1RF_0RA1RG_---1RA") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4123_12 : ~halts (TM_from_str "1RB0LE_1RC0RA_0RD0RG_1LE0RE_1LA0LF_1LE1LE_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LA_0LD0LG_1RE0LE_1RA0RF_1RE1RE_1LD---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4123_13 : ~halts (TM_from_str "1RB0LE_1RC0RA_1RD1RA_1LA0LF_0LB0LD_1RG1RF_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LA_1LD1LA_1RA0RF_0RB0RD_1LG1LF_1RE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4123_14 : ~halts (TM_from_str "1RB0LE_1RC0RE_1RD1LG_1LA0LB_1RF0LA_1RB0RD_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LE_1LD1RG_1RA0RB_1LF0RA_1LB0LD_---0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4123_15 : ~halts (TM_from_str "1RB0LE_1RC1RC_0RD0RG_1RE0LF_1LA0LD_1RG1LD_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LC_0LD0LG_1LE0RF_1RA0RD_1LG1RD_0LE---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4123_16 : ~halts (TM_from_str "1RB0LE_1RC1RE_0RD0LE_1LB1RG_1LC1LF_0RA1LB_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LE_0LD0RE_1RB1LG_1RC1RF_0LA1RB_0LF---") (CPS_LRU_FAR 20000 10000 2 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4123_17 : ~halts (TM_from_str "1RB0LE_1RC1RF_0LC0RD_1LE---_1LA0LA_1LF0RG_0LB1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LF_0RC0LD_1RE---_1RA0RA_1RF0LG_0RB1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4123_18 : ~halts (TM_from_str "1RB0LF_0LC0RD_---1LA_1RE1RA_1RA1LC_1LG1LB_1RG1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0LD_---1RA_1LE1LA_1LA1RC_1RG1RB_1LG1LE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4123_19 : ~halts (TM_from_str "1RB0LF_0LC0RD_1RD1LC_1RG1RE_0RF1LA_0LD0LE_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0LD_1LD1RC_1LG1LE_0LF1RA_0RD0RE_1LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4123_20 : ~halts (TM_from_str "1RB0LF_0LC0RE_1RD1LD_1LA1LC_0RA1RE_1LC0LG_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0LE_1LD1RD_1RA1RC_0LA1LE_1RC0RG_---0RB") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4123_21 : ~halts (TM_from_str "1RB0LF_0LC1LC_1LF1RD_0RE1RG_0RB---_1LA0LA_1LG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC1RC_1RF1LD_0LE1LG_0LB---_1RA0RA_1RG0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4123_22 : ~halts (TM_from_str "1RB0LF_0LC1LD_0LG1LD_1RE1LC_1RA1LF_---0RD_1RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC1RD_0RG1RD_1LE1RC_1LA1RF_---0LD_1LE0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4123_23 : ~halts (TM_from_str "1RB0LF_0LC1LF_1RD1LC_1LE0RC_---1LA_1LC1LG_1LD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC1RF_1LD1RC_1RE0LC_---1RA_1RC1RG_1RD0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4123_24 : ~halts (TM_from_str "1RB0LF_0LC1RC_1RE0LD_1LA0RB_0LE0RF_1RB1RG_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC1LC_1LE0RD_1RA0LB_0RE0LF_1LB1LG_1RC---") (RWL_mod_FAR 40000 20000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
