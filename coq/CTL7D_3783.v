(* CTL7D_3783.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3783) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3783_00 : ~halts (TM_from_str "1RB0LG_1LC1RE_1LA0LD_0RA0LA_1LF0RC_---0LG_1LE1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LE_1RA0RD_0LA0RA_1RF0LC_---0RG_1RE1RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3783_01 : ~halts (TM_from_str "1RB0LG_1LC1RE_1RD1LC_0RE1RD_1LF1RA_1LG---_0LC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LE_1LD1RC_0LE1LD_1RF1LA_1RG---_0RC1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3783_02 : ~halts (TM_from_str "1RB0LG_1LC1RF_0LC0LD_1LE1LD_0RB1LA_1LE0RE_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LF_0RC0RD_1RE1RD_0LB1RA_1RE0LE_---1LB") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3783_03 : ~halts (TM_from_str "1RB0LG_1LC1RF_0LE0LD_0RC0LD_1RE0RB_---1RA_1LD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LF_0RE0RD_0LC0RD_1LE0LB_---1LA_1RD1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3783_04 : ~halts (TM_from_str "1RB0LG_1RC---_1LD0RG_1LF1RE_1RC1RD_0LG1LG_1RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC---_1RD0LG_1RF1LE_1LC1LD_0RG1RG_1LA0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3783_05 : ~halts (TM_from_str "1RB0LG_1RC---_1LD1RE_1RF0LC_0RC1LA_0LG1LF_1RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC---_1RD1LE_1LF0RC_0LC1RA_0RG1RF_1LE0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3783_06 : ~halts (TM_from_str "1RB0LG_1RC0LF_1LD0RB_0LA1LE_1RA1LD_0RE1RB_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0RF_1RD0LB_0RA1RE_1LA1RD_0LE1LB_---0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3783_07 : ~halts (TM_from_str "1RB0LG_1RC0RA_1LC1RD_1RA0RE_1LF---_0LD1LA_1RD1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LA_1RC1LD_1LA0LE_1RF---_0RD1RA_1LD1RF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3783_08 : ~halts (TM_from_str "1RB0LG_1RC0RF_0RD---_1LE1RB_1RF0LE_1LA1RD_0LF0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LF_0LD---_1RE1LB_1LF0RE_1RA1LD_0RF0RG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3783_09 : ~halts (TM_from_str "1RB0LG_1RC0RF_0RD1LA_0RE---_1LA0RA_1LE0LE_0LB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LF_0LD1RA_0LE---_1RA0LA_1RE0RE_0RB1RA") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3783_10 : ~halts (TM_from_str "1RB0LG_1RC0RF_1LD0LF_1RC1LE_0LA0LD_1RB1RA_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LF_1RD0RF_1LC1RE_0RA0RD_1LB1LA_---1LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3783_11 : ~halts (TM_from_str "1RB0LG_1RC1LB_0LC1LD_1LA1RE_0RD0LF_---1RD_1RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1RB_0RC1RD_1RA1LE_0LD0RF_---1LD_1LE0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3783_12 : ~halts (TM_from_str "1RB0LG_1RC1LB_1LD0RB_---0LE_1LA1LF_0LB0LA_0LD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1RB_1RD0LB_---0RE_1RA1RF_0RB0RA_0RD0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3783_13 : ~halts (TM_from_str "1RB0LG_1RC1LF_0RD---_1RE0LB_1RF0LD_1LG0RA_1LE0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1RF_0LD---_1LE0RB_1LF0RD_1RG0LA_1RE0LB") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3783_14 : ~halts (TM_from_str "1RB0LG_1RC1RA_1LD0RA_1LF1LE_---1LC_1RC0LA_1LF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LA_1RD0LA_1RF1RE_---1RC_1LC0RA_1RF1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3783_15 : ~halts (TM_from_str "1RB0LG_1RC1RB_0LD0RA_1RG0LE_---1LF_1LD0RE_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LB_0RD0LA_1LG0RE_---1RF_1RD0LE_1RA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3783_16 : ~halts (TM_from_str "1RB0LG_1RC1RB_0LD1RD_0RG1RE_0RF---_1LF1RA_1RC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LB_0RD1LD_0LG1LE_0LF---_1RF1LA_1LC0RA") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3783_17 : ~halts (TM_from_str "1RB0LG_1RC1RF_1RD1RG_0LD0RE_1LF1RD_0LG---_0RB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LF_1LD1LG_0RD0LE_1RF1LD_0RG---_0LB0RA") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3783_18 : ~halts (TM_from_str "1RB0LG_1RC1RG_1RD---_1LE1LD_1RB1LF_1LE0LF_0RA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LG_1LD---_1RE1RD_1LB1RF_1RE0RF_0LA1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3783_19 : ~halts (TM_from_str "1RB0RA_0LC0LB_0RF1LD_1LE1LG_1LB---_1LC1RA_1LG1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0RB_0LF1RD_1RE1RG_1RB---_1RC1LA_1RG1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3783_20 : ~halts (TM_from_str "1RB0RA_0LC0LB_0RF1LD_1LE1LG_1LB---_1RA1LB_1RC1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0RB_0LF1RD_1RE1RG_1RB---_1LA1RB_1LC1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3783_21 : ~halts (TM_from_str "1RB0RA_0LC0LB_0RG1LD_1LE1LC_0RF---_1LF1LB_1RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0RB_0LG1RD_1RE1RC_0LF---_1RF1RB_1LA0RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3783_22 : ~halts (TM_from_str "1RB0RA_0LC0LF_1RC1LD_1LE0RA_0LB0LC_---1LG_1LG1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0RF_1LC1RD_1RE0LA_0RB0RC_---1RG_1RG1RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3783_23 : ~halts (TM_from_str "1RB0RA_0LC0LG_0RG1LD_0LE1LF_1RF---_1RC1LB_1RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0RG_0LG1RD_0RE1RF_1LF---_1LC1RB_1LA0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3783_24 : ~halts (TM_from_str "1RB0RA_0LC0RC_1RE0LD_1LC1LD_0RF0RA_0RG1RA_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0LC_1LE0RD_1RC1RD_0LF0LA_0LG1LA_0RD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
