(* CTL7D_1872.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1872) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1872_00 : ~halts (TM_from_str "1RB0LE_1RC1LA_1LD1LB_---1LC_1LF0LB_1RG1LF_1LC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1RA_1RD1RB_---1RC_1RF0RB_1LG1RF_1RC0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1872_01 : ~halts (TM_from_str "1RB0LE_1RC1LD_1LD1RF_0LE1LD_0RB0LG_1RC0RA_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1RD_1RD1LF_0RE1RD_0LB0RG_1LC0LA_---0RF") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1872_02 : ~halts (TM_from_str "1RB0LE_1RC1LE_0RD1LC_1RE1RF_1LF1RA_---1LG_1LD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1RE_0LD1RC_1LE1LF_1RF1LA_---1RG_1RD0RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1872_03 : ~halts (TM_from_str "1RB0LE_1RC1RA_1LD0RF_1RA1LD_1LD1LA_0RG---_0RB1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LA_1RD0LF_1LA1RD_1RD1RA_0LG---_0LB1LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1872_04 : ~halts (TM_from_str "1RB0LE_1RC1RB_1RD---_1LA0RD_1LF0LA_0LG0LF_1RG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LB_1LD---_1RA0LD_1RF0RA_0RG0RF_1LG0LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1872_05 : ~halts (TM_from_str "1RB0LE_1RC1RD_0LD1LE_1RF0LC_0LD1LC_0RG---_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LD_0RD1RE_1LF0RC_0RD1RC_0LG---_0LA1LG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1872_06 : ~halts (TM_from_str "1RB0LE_1RC1RD_1LB0RF_---1LA_0LG1LB_1LE0RA_0RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LD_1RB0LF_---1RA_0RG1RB_1RE0LA_0LA1LF") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1872_07 : ~halts (TM_from_str "1RB0LE_1RC1RF_1RD1RC_1LA0RG_1LA0LA_0LG---_1LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LF_1LD1LC_1RA0LG_1RA0RA_0RG---_1RD0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1872_08 : ~halts (TM_from_str "1RB0LE_1RC1RG_0LD---_0LC1LA_1RF1LE_0RB0RD_1LD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LG_0RD---_0RC1RA_1LF1RE_0LB0LD_1RD0LE") (RWL_mod_FAR 40000 20000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1872_09 : ~halts (TM_from_str "1RB0LE_1RC1RG_1LD0RF_0RA1LD_1LB1LE_0LD0LA_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LG_1RD0LF_0LA1RD_1RB1RE_0RD0RA_---1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1872_10 : ~halts (TM_from_str "1RB0LF_0LC0LA_---1LD_1LE1LD_1RF0LB_0RG1RF_1RA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0RA_---1RD_1RE1RD_1LF0RB_0LG1LF_1LA1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1872_11 : ~halts (TM_from_str "1RB0LF_0LC0RA_1LA1RD_1RE0RE_1RC0RG_0RB0LA_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0LA_1RA1LD_1LE0LE_1LC0LG_0LB0RA_1LD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1872_12 : ~halts (TM_from_str "1RB0LF_0LC0RD_1RE1LA_0RC1LD_0LA1LE_1LC0LG_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0LD_1LE1RA_0LC1RD_0RA1RE_1RC0RG_1RA---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1872_13 : ~halts (TM_from_str "1RB0LF_0LC1RB_0LD1LC_1RE0LE_1RA0LG_---0RD_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC1LB_0RD1RC_1LE0RE_1LA0RG_---0LD_---0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1872_14 : ~halts (TM_from_str "1RB0LF_0LC1RD_1RD1LA_0RE0RG_1LB0RA_1LB0LE_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC1LD_1LD1RA_0LE0LG_1RB0LA_1RB0RE_0RA---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1872_15 : ~halts (TM_from_str "1RB0LF_0RC---_1RD0RE_1LE---_0LA1LE_0RG0LG_1LE1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC---_1LD0LE_1RE---_0RA1RE_0LG0RG_1RE1LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1872_16 : ~halts (TM_from_str "1RB0LF_0RC0LF_1RD1LF_1LD1RE_0RG1LF_1LC0LA_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0RF_1LD1RF_1RD1LE_0LG1RF_1RC0RA_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1872_17 : ~halts (TM_from_str "1RB0LF_0RC0RA_1LD1RF_1LE0LE_1RB0LD_0RG0RA_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LA_1RD1LF_1RE0RE_1LB0RD_0LG0LA_0RE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1872_18 : ~halts (TM_from_str "1RB0LF_0RC0RB_1LD0RA_1LE1LC_1RC1LA_1LF1LG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LB_1RD0LA_1RE1RC_1LC1RA_1RF1RG_0RD---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1872_19 : ~halts (TM_from_str "1RB0LF_0RC0RD_1LC1LD_0RE1RF_0RG0LF_1RA0LA_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LD_1RC1RD_0LE1LF_0LG0RF_1LA0RA_0RA---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1872_20 : ~halts (TM_from_str "1RB0LF_0RC0RE_1LD0RA_0LE0LF_---1RC_1LG1RF_0LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LE_1RD0LA_0RE0RF_---1LC_1RG1LF_0RA0RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1872_21 : ~halts (TM_from_str "1RB0LF_0RC0RF_0LD1RD_0RE0RF_1LF---_1LG0LA_1LB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LF_0RD1LD_0LE0LF_1RF---_1RG0RA_1RB0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1872_22 : ~halts (TM_from_str "1RB0LF_0RC0RG_0LD0RD_0RE1LA_1LF---_1LA0RF_1RB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LG_0RD0LD_0LE1RA_1RF---_1RA0LF_1LB0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1872_23 : ~halts (TM_from_str "1RB0LF_0RC1LD_1LA1RD_0RG1RE_0RG1RC_1LA1LF_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1RD_1RA1LD_0LG1LE_0LG1LC_1RA1RF_---1LB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1872_24 : ~halts (TM_from_str "1RB0LF_0RC1LF_1RD0RA_1LE0RG_0LB1LE_1RE0LA_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1RF_1LD0LA_1RE0LG_0RB1RE_1LE0RA_---1LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
