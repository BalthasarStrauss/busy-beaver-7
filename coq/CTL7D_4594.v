(* CTL7D_4594.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4594) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4594_00 : ~halts (TM_from_str "1RB0RB_1LC1LD_1LB1RD_1RF0RE_0RD0LB_0LA1RG_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1RD_1RB1LD_1LF0LE_0LD0RB_0RA1LG_---1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4594_01 : ~halts (TM_from_str "1RB0RC_0RC---_0LD0LG_1LE0RF_1RF0LE_1LC0RD_1RC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC---_0RD0RG_1RE0LF_1LF0RE_1RC0LD_1LC1RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4594_02 : ~halts (TM_from_str "1RB0RC_1RC1RF_1LD1RC_0RC1LE_1LA0LD_1RG1RF_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC1LF_1RD1LC_0LC1RE_1RA0RD_1LG1LF_---0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4594_03 : ~halts (TM_from_str "1RB0RD_0LC1RA_1LA1LD_0LE1LF_0RB1LE_0LE1LG_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0RC1LA_1RA1RD_0RE1RF_0LB1RE_0RE1RG_---1RC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4594_04 : ~halts (TM_from_str "1RB0RD_0RC1RD_0LD0RG_1LE1RB_1RF1LF_1LA0LE_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC1LD_0RD0LG_1RE1LB_1LF1RF_1RA0RE_1LF---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4594_05 : ~halts (TM_from_str "1RB0RD_1LC0LE_0RF1LD_1RB0LC_1LG1RA_1RE1RG_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0RE_0LF1RD_1LB0RC_1RG1LA_1LE1LG_---0LF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4594_06 : ~halts (TM_from_str "1RB0RD_1RC1RA_0LD1RG_1RF1LE_0LF1LE_0RB1LF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1LA_0RD1LG_1LF1RE_0RF1RE_0LB1RF_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4594_07 : ~halts (TM_from_str "1RB0RE_0LC1RA_1LA1LD_1LC1LG_0LF1LE_0RB1LF_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC1LA_1RA1RD_1RC1RG_0RF1RE_0LB1RF_---1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4594_08 : ~halts (TM_from_str "1RB0RE_1LC1LB_0RA0LD_1LE0LF_1RA1LE_1LG1LC_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RB_0LA0RD_1RE0RF_1LA1RE_1RG1RC_---1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4594_09 : ~halts (TM_from_str "1RB0RE_1LC1RA_1LD0LC_0RA0LB_1RA1LF_0LE0LG_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LA_1RD0RC_0LA0RB_1LA1RF_0RE0RG_---1RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4594_10 : ~halts (TM_from_str "1RB0RE_1LC1RB_0RA1LD_1LB0LC_1RF1RA_---0RG_1RG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LB_0LA1RD_1RB0RC_1LF1LA_---0LG_1LG0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4594_11 : ~halts (TM_from_str "1RB0RF_1LC---_0LD1LB_1LE0LD_1LF1LG_0RA0RG_1LD1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC---_0RD1RB_1RE0RD_1RF1RG_0LA0LG_1RD1LF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4594_12 : ~halts (TM_from_str "1RB0RF_1LC1RG_1LE1LD_0RE1LB_1RA0LD_0RD1RE_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LG_1RE1RD_0LE1RB_1LA0RD_0LD1LE_---0RA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4594_13 : ~halts (TM_from_str "1RB0RF_1RC---_1LD1LA_0RG0LE_0RE1LF_1LC0LD_1RC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC---_1RD1RA_0LG0RE_0LE1RF_1RC0RD_1LC1LG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4594_14 : ~halts (TM_from_str "1RB0RG_1RC0RA_1LC1RD_1LF0RE_0RD0LC_1LD0LB_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LA_1RC1LD_1RF0LE_0LD0RC_1RD0RB_---0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4594_15 : ~halts (TM_from_str "1RB1LD_0LC0RD_---0RD_1RE0LG_1RF1LE_0LD0RB_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC0LD_---0LD_1LE0RG_1LF1RE_0RD0LB_1RA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4594_16 : ~halts (TM_from_str "1RB1LD_0RC1RE_1RD1RG_1LA0LA_1RF1RB_0LA---_0LD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LE_1LD1LG_1RA0RA_1LF1LB_0RA---_0RD0LC") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4594_17 : ~halts (TM_from_str "1RB1LD_1LB0RC_1LA1RC_1LC1LE_1LF0LA_---1RG_1LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RB0LC_1RA1LC_1RC1RE_1RF0RA_---1LG_1RA0RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4594_18 : ~halts (TM_from_str "1RB1LD_1LC0RD_---1LD_1RE0LG_1RF1LE_0LD0RB_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LD_---1RD_1LE0RG_1LF1RE_0RD0LB_1RA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4594_19 : ~halts (TM_from_str "1RB1LG_1LC1RE_0LD0LC_1LA1LF_0RB1RE_0LC0RB_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LE_0RD0RC_1RA1RF_0LB1LE_0RC0LB_1RA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4594_20 : ~halts (TM_from_str "1RB1RA_1LC0LD_1RF1LD_0RA1LE_0RC0LB_0RG0RC_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0RD_1LF1RD_0LA1RE_0LC0RB_0LG0LC_---1LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4594_21 : ~halts (TM_from_str "1RB1RA_1LC0RB_1RA0LD_0LE0LG_1RF---_0RF1RC_0RC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LB_1LA0RD_0RE0RG_1LF---_0LF1LC_0LC0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4594_22 : ~halts (TM_from_str "1RB1RA_1LC0RB_1RG1LD_1LE0RG_1LF0LB_0RA---_1LB1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LB_1LG1RD_1RE0LG_1RF0RB_0LA---_1RB1LD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4594_23 : ~halts (TM_from_str "1RB1RA_1LC1RD_0RB0LC_1LE1LD_0RF1RA_---1RG_1LB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LD_0LB0RC_1RE1RD_0LF1LA_---1LG_1RB0LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4594_24 : ~halts (TM_from_str "1RB1RA_1LC1RD_0RD0LC_1RA1LE_0RF1LB_---1RG_0RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LD_0LD0RC_1LA1RE_0LF1RB_---1LG_0LA0LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
