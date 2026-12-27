(* CTL7D_5647.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5647) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5647_00 : ~halts (TM_from_str "1RB0LF_1LC0LE_0RD0LB_1RG0RA_0LC0RF_1RA0RE_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0RE_0LD0RB_1LG0LA_0RC0LF_1LA0LE_1LF---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5647_01 : ~halts (TM_from_str "1RB0LF_1LC0RB_1LD1LA_0LC1LE_1RC0RF_0RG1RB_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LB_1RD1RA_0RC1RE_1LC0LF_0LG1LB_1LE---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5647_02 : ~halts (TM_from_str "1RB0LF_1LC0RB_1LD1LA_0LC1LE_1RF0RG_---0RG_0LA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LB_1RD1RA_0RC1RE_1LF0LG_---0LG_0RA1LB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5647_03 : ~halts (TM_from_str "1RB0LF_1LC0RE_0LD0LC_1LA1RA_0RA1RB_1LG---_1LB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LE_0RD0RC_1RA1LA_0LA1LB_1RG---_1RB1LG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5647_04 : ~halts (TM_from_str "1RB0LF_1LC0RF_0RA0LD_1LE1LB_0RB0LG_0LC0RA_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LF_0LA0RD_1RE1RB_0LB0RG_0RC0LA_1RA---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5647_05 : ~halts (TM_from_str "1RB0LF_1LC0RF_0RC0LD_1LE0LG_1RE0LB_1RG---_0RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LF_0LC0RD_1RE0RG_1LE0RB_1LG---_0LA0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5647_06 : ~halts (TM_from_str "1RB0LF_1LC1RB_1RF1LD_1LA1LE_0LG0LC_0RA0RB_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LB_1LF1RD_1RA1RE_0RG0RC_0LA0LB_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5647_07 : ~halts (TM_from_str "1RB0LF_1LC1RC_0LD0LB_0RA0LE_1LG0RF_1RD---_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LC_0RD0RB_0LA0RE_1RG0LF_1LD---_0LC---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5647_08 : ~halts (TM_from_str "1RB0LF_1LC1RD_0RB0LC_1RA0RE_1LA0RF_1LA1LG_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LD_0LB0RC_1LA0LE_1RA0LF_1RA1RG_---0RA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5647_09 : ~halts (TM_from_str "1RB0LF_1LC1RE_---1LD_1LE1LA_0RA1LF_0LG0RB_1RE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LE_---1RD_1RE1RA_0LA1RF_0RG0LB_1LE0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5647_10 : ~halts (TM_from_str "1RB0LF_1LC1RF_0RE0LD_0RB1LD_1LE1LA_0RC1LG_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LF_0LE0RD_0LB1RD_1RE1RA_0LC1RG_---1LC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5647_11 : ~halts (TM_from_str "1RB0LF_1RC0LB_1RD1RA_0RE1RG_1LE0RC_1LB0LF_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0RB_1LD1LA_0LE1LG_1RE0LC_1RB0RF_0LD---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5647_12 : ~halts (TM_from_str "1RB0LF_1RC0LG_0RD1RG_0LE0LA_1LF---_0LB1LA_1LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0RG_0LD1LG_0RE0RA_1RF---_0RB1RA_1RD0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5647_13 : ~halts (TM_from_str "1RB0LF_1RC0RB_1RD1RG_1LE0LA_1RB1LA_0RB0LD_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LB_1LD1LG_1RE0RA_1LB1RA_0LB0RD_---1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5647_14 : ~halts (TM_from_str "1RB0LF_1RC0RF_0LD1LB_1LA1LE_0RA0LD_0LE0LG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LF_0RD1RB_1RA1RE_0LA0RD_0RE0RG_0LE---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5647_15 : ~halts (TM_from_str "1RB0LF_1RC1LB_1LD0RC_1LE0RB_0LD0LA_1RE0LG_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1RB_1RD0LC_1RE0LB_0RD0RA_1LE0RG_1RB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5647_16 : ~halts (TM_from_str "1RB0LF_1RC1LD_1LB1RB_1LG1RE_1RF0LD_1LA0RE_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1RD_1RB1LB_1RG1LE_1LF0RD_1RA0LE_---1RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5647_17 : ~halts (TM_from_str "1RB0LF_1RC1RB_1LD0RG_0RB1LE_0RC1LA_1RD0LE_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LB_1RD0LG_0LB1RE_0LC1RA_1LD0RE_1LF---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5647_18 : ~halts (TM_from_str "1RB0LF_1RC1RD_1LD1RA_0RB1LE_---0LA_1RG1LG_0RC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LD_1RD1LA_0LB1RE_---0RA_1LG1RG_0LC1RA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5647_19 : ~halts (TM_from_str "1RB0LF_1RC1RF_1LD1LG_0RA1RE_---1LA_1RD0LC_0RB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LF_1RD1RG_0LA1LE_---1RA_1LD0RC_0LB0LF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5647_20 : ~halts (TM_from_str "1RB0LG_0LC0RA_1LE1RD_0RB---_0RA0LF_1LA0RB_0LE1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0LA_1RE1LD_0LB---_0LA0RF_1RA0LB_0RE1RD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5647_21 : ~halts (TM_from_str "1RB0LG_0RC0LA_0LD0LA_0RE---_1LF0RB_0LG1LC_0RG1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0RA_0RD0RA_0LE---_1RF0LB_0RG1RC_0LG1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5647_22 : ~halts (TM_from_str "1RB0LG_0RC0LG_1LD0RE_1LC---_1RD1RF_1LB1RE_0LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0RG_1RD0LE_1RC---_1LD1LF_1RB1LE_0RA0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5647_23 : ~halts (TM_from_str "1RB0LG_0RC0RD_1LA1LC_1RE---_1LF0RE_1RA0LC_0LF0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LD_1RA1RC_1LE---_1RF0LE_1LA0RC_0RF0LD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5647_24 : ~halts (TM_from_str "1RB0LG_0RC0RF_1RD1LE_1LC0LG_1LB1LC_1RD1RF_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LF_1LD1RE_1RC0RG_1RB1RC_1LD1LF_---1RA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
