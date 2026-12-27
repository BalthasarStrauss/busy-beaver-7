(* CTL7D_3222.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3222) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3222_00 : ~halts (TM_from_str "1RB0LF_1LC0RE_1LD1LB_1LE1LF_0RA0LB_1RG---_0RA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LE_1RD1RB_1RE1RF_0LA0RB_1LG---_0LA1RE") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3222_01 : ~halts (TM_from_str "1RB0LF_1LC0RG_1LD1LB_1LE0LD_0LF0RE_1RG---_0RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LG_1RD1RB_1RE0RD_0RF0LE_1LG---_0LA0RB") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3222_02 : ~halts (TM_from_str "1RB0LF_1LC0RG_1RE0LD_1LC0LC_1RA0RF_1RE1RE_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LG_1LE0RD_1RC0RC_1LA0LF_1LE1LE_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3222_03 : ~halts (TM_from_str "1RB0LF_1LC1LB_1LD0LB_1RE1RA_---0RF_1RD1RG_0LE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1RB_1RD0RB_1LE1LA_---0LF_1LD1LG_0RE1LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3222_04 : ~halts (TM_from_str "1RB0LF_1LC1RA_0LD0LC_0RE0RA_1RE0RA_1LG0LA_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LA_0RD0RC_0LE0LA_1LE0LA_1RG0RA_---1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3222_05 : ~halts (TM_from_str "1RB0LF_1LC1RD_1LA1LA_1RA0RE_0RC---_0LG0LA_1RD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LD_1RA1RA_1LA0LE_0LC---_0RG0RA_1LD0LB") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3222_06 : ~halts (TM_from_str "1RB0LF_1LC1RE_0LA0LD_1RE0LE_0RB0LG_0RE1RE_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LE_0RA0RD_1LE0RE_0LB0RG_0LE1LE_---1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3222_07 : ~halts (TM_from_str "1RB0LF_1LC1RE_0LE0LD_1LC1RG_0RA1RF_1RE1RG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LE_0RE0RD_1RC1LG_0LA1LF_1LE1LG_0RA---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3222_08 : ~halts (TM_from_str "1RB0LF_1LC1RF_0RA0LD_1RE1LG_1LA0RC_1LD0RE_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LF_0LA0RD_1LE1RG_1RA0LC_1RD0LE_---0RA") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3222_09 : ~halts (TM_from_str "1RB0LF_1LC1RG_---1RD_1LA0RE_1LF1RA_0LD1LA_1LC1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LG_---1LD_1RA0LE_1RF1LA_0RD1RA_1RC1LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3222_10 : ~halts (TM_from_str "1RB0LF_1LC1RG_1RE0LD_1LC0LC_1RA0RF_1LF1RE_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LG_1LE0RD_1RC0RC_1LA0LF_1RF1LE_1RF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3222_11 : ~halts (TM_from_str "1RB0LF_1RC0LG_1RD0RA_1RE1RC_1LA1LE_---1LG_0LA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0RG_1LD0LA_1LE1LC_1RA1RE_---1RG_0RA1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3222_12 : ~halts (TM_from_str "1RB0LF_1RC0RA_1LD1RE_1LA1LE_0LG0RC_1LA0LC_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_1RD1LE_1RA1RE_0RG0LC_1RA0RC_---1RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3222_13 : ~halts (TM_from_str "1RB0LF_1RC0RC_1RD0LF_1LE1RG_1LA0LE_1RA0RD_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LC_1LD0RF_1RE1LG_1RA0RE_1LA0LD_1LC---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3222_14 : ~halts (TM_from_str "1RB0LF_1RC0RF_0RD0RE_1LB1LA_1LF1RG_0LA0LD_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LF_0LD0LE_1RB1RA_1RF1LG_0RA0RD_0LB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3222_15 : ~halts (TM_from_str "1RB0LF_1RC0RG_1LD0LE_1RE1RD_1LF0RA_1RE0LA_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LG_1RD0RE_1LE1LD_1RF0LA_1LE0RA_0RB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3222_16 : ~halts (TM_from_str "1RB0LF_1RC0RG_1LD1RA_1LF0LE_---0RD_1LA0LD_1RB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LG_1RD1LA_1RF0RE_---0LD_1RA0RD_1LB0RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3222_17 : ~halts (TM_from_str "1RB0LF_1RC1LA_0RD0LD_1LE1RB_0LB---_1LG1LE_0RD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1RA_0LD0RD_1RE1LB_0RB---_1RG1RE_0LD0RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3222_18 : ~halts (TM_from_str "1RB0LF_1RC1LA_0RD0LG_1RE0RG_1LF1RE_---1LB_1RD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1RA_0LD0RG_1LE0LG_1RF1LE_---1RB_1LD1RG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3222_19 : ~halts (TM_from_str "1RB0LF_1RC1LB_0RD1RC_0RE1RA_1LF---_1LF1LG_0LB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1RB_0LD1LC_0LE1LA_1RF---_1RF1RG_0RB1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3222_20 : ~halts (TM_from_str "1RB0LF_1RC1LB_1LD0RB_0LE1LE_1LA0RA_1LB0LG_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1RB_1RD0LB_0RE1RE_1RA0LA_1RB0RG_---0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3222_21 : ~halts (TM_from_str "1RB0LF_1RC1RA_1LD1RG_0LE0LD_1RE0RB_0RD1LA_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LA_1RD1LG_0RE0RD_1LE0LB_0LD1RA_1LD---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3222_22 : ~halts (TM_from_str "1RB0LF_1RC1RC_1LD0LF_1LE1LD_0RA0LC_1RE1LG_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LC_1RD0RF_1RE1RD_0LA0RC_1LE1RG_---0LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3222_23 : ~halts (TM_from_str "1RB0LF_1RC1RC_1LD0LG_1LE1LD_1RF0LC_0RD1RG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LC_1RD0RG_1RE1RD_1LF0RC_0LD1LG_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3222_24 : ~halts (TM_from_str "1RB0LF_1RC1RC_1LD1LG_1LE1LD_1RF0LC_0RD0RA_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LC_1RD1RG_1RE1RD_1LF0RC_0LD0LA_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
