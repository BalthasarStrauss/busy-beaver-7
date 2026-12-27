(* CTL7D_5920.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5920) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5920_00 : ~halts (TM_from_str "1RB1LB_0RC0RE_1LD0RF_0LD1RA_1LE0RC_1RG0RB_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0LE_1RD0LF_0RD1LA_1RE0LC_1LG0LB_1RA---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5920_01 : ~halts (TM_from_str "1RB1LB_0RC0RF_0LD0RB_1LE0LG_0LA1LF_1LD1RB_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0LF_0RD0LB_1RE0RG_0RA1RF_1RD1LB_0RE---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5920_02 : ~halts (TM_from_str "1RB1LB_0RC1LA_0RD0LB_1LD0LE_1RF1LE_1RC0RG_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC1RA_0LD0RB_1RD0RE_1LF1RE_1LC0LG_---0LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5920_03 : ~halts (TM_from_str "1RB1LB_0RC1LE_0RD1RC_1LA0LB_0LG0LF_1RD1LD_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC1RE_0LD1LC_1RA0RB_0RG0RF_1LD1RD_0RF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5920_04 : ~halts (TM_from_str "1RB1LB_0RC1LF_1LD0RE_0LE---_1LA1RE_0LG0LA_1RE1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC1RF_1RD0LE_0RE---_1RA1LE_0RG0RA_1LE1RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5920_05 : ~halts (TM_from_str "1RB1LB_0RC1LF_1LD1RC_0LA0LE_0RA0RF_1LG0RA_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC1RF_1RD1LC_0RA0RE_0LA0LF_1RG0LA_0RD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5920_06 : ~halts (TM_from_str "1RB1LB_1LC---_1LD0RD_0LA0RE_1LF1RE_0LC1LG_1RD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC---_1RD0LD_0RA0LE_1RF1LE_0RC1RG_1LD0RF") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5920_07 : ~halts (TM_from_str "1RB1LB_1LC0LA_1LD0LB_1LE1LG_1RF0RE_0LB1RE_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0RA_1RD0RB_1RE1RG_1LF0LE_0RB1LE_---1LE") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5920_08 : ~halts (TM_from_str "1RB1LB_1LC0LB_0RF1RD_---1RE_1LA0RA_0RD0RG_1LF1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0RB_0LF1LD_---1LE_1RA0LA_0LD0LG_1RF1LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5920_09 : ~halts (TM_from_str "1RB1LB_1LC0LD_1RF1LD_0RE1LG_0RB1RE_1LB1RC_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0RD_1LF1RD_0LE1RG_0LB1LE_1RB1LC_---0RA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5920_10 : ~halts (TM_from_str "1RB1LB_1LC0LF_1LD0RC_1RE0LA_1LE1RC_0LG0LD_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0RF_1RD0LC_1LE0RA_1RE1LC_0RG0RD_1RD---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5920_11 : ~halts (TM_from_str "1RB1LB_1RC---_1LD0RC_0LE0LD_0RF1LG_0RA1RD_1LF1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC---_1RD0LC_0RE0RD_0LF1RG_0LA1LD_1RF1RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5920_12 : ~halts (TM_from_str "1RB1LB_1RC0RB_1LD1RB_1LE1LC_0LG0LF_1RA1LF_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0LB_1RD1LB_1RE1RC_0RG0RF_1LA1RF_0RC---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5920_13 : ~halts (TM_from_str "1RB1LB_1RC0RB_1LD1RB_1LF0LE_1LG0LD_1RC---_1LA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0LB_1RD1LB_1RF0RE_1RG0RD_1LC---_1RA1LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5920_14 : ~halts (TM_from_str "1RB1LC_0LA1LF_1LD0LG_1RE0LF_1RC1RD_0RD1LB_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1RF_1RD0RG_1LE0RF_1LC1LD_0LD1RB_---0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5920_15 : ~halts (TM_from_str "1RB1LC_0LC0LD_1LF1LA_---1LE_1RF0LD_1LC0RG_0RC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RC0RD_1RF1RA_---1RE_1LF0RD_1RC0LG_0LC1LG") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5920_16 : ~halts (TM_from_str "1RB1LC_0RC0RG_0RD0RB_1RE1LF_1LA---_0LF1RA_1LG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC0LG_0LD0LB_1LE1RF_1RA---_0RF1LA_1RG0LC") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5920_17 : ~halts (TM_from_str "1RB1LC_1LA---_1RD0LG_0RA1RE_0RF1RE_1LB1RG_0RC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA---_1LD0RG_0LA1LE_0LF1LE_1RB1LG_0LC0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5920_18 : ~halts (TM_from_str "1RB1LC_1LA0RE_0RD0LA_1RA0RE_1RF0LD_---0RG_0LA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LE_0LD0RA_1LA0LE_1LF0RD_---0LG_0RA1LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5920_19 : ~halts (TM_from_str "1RB1LC_1LA0RF_0RD1LG_1LE1RD_---0LF_0RA1RB_0LF0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LF_0LD1RG_1RE1LD_---0RF_0LA1LB_0RF0RE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5920_20 : ~halts (TM_from_str "1RB1LC_1LA1RB_1LD1LG_0LE0RB_0LF0RD_0RB---_1RE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LB_1RD1RG_0RE0LB_0RF0LD_0LB---_1LE0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5920_21 : ~halts (TM_from_str "1RB1LC_1LA1RD_0LB1LA_0RE0RE_0LG1RF_1RE0LA_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LD_0RB1RA_0LE0LE_0RG1LF_1LE0RA_---1RF") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5920_22 : ~halts (TM_from_str "1RB1LC_1LA1RG_1RD0LE_1RB1RC_0RA1LF_1LF1LA_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LG_1LD0RE_1LB1LC_0LA1RF_1RF1RA_---0LD") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5920_23 : ~halts (TM_from_str "1RB1LC_1LC1LB_0RF0LD_1RE1LG_0RC---_1LA1RF_0LE0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1RB_0LF0RD_1LE1RG_0LC---_1RA1LF_0RE0RF") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5920_24 : ~halts (TM_from_str "1RB1LC_1RC0LE_1LD0RF_0LG1LE_0LA0LF_0RB1RF_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0RE_1RD0LF_0RG1RE_0RA0RF_0LB1LF_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
