(* CTL7D_2371.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2371) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2371_00 : ~halts (TM_from_str "1RB1RF_0RC0LE_1LD0RG_1LE1LA_1RD0LB_0RD0RA_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0RE_1RD0LG_1RE1RA_1LD0RB_0LD0LA_0RC---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2371_01 : ~halts (TM_from_str "1RB1RF_0RC0RA_1LD---_1LE0LE_1RB0LD_0LF0LG_1RB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0LA_1RD---_1RE0RE_1LB0RD_0RF0RG_1LB1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_2371_02 : ~halts (TM_from_str "1RB1RF_0RC0RA_1LD0LE_1RC0LG_---1LA_0RA1RD_1LF1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0LA_1RD0RE_1LC0RG_---1RA_0LA1LD_1RF1RD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2371_03 : ~halts (TM_from_str "1RB1RF_0RC0RA_1LD1RG_1LE0LE_1RB0LD_1LA1LG_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0LA_1RD1LG_1RE0RE_1LB0RD_1RA1RG_---0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2371_04 : ~halts (TM_from_str "1RB1RF_0RC0RE_1LD0LG_0LE0LD_1LF0LC_0RA1RC_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0LE_1RD0RG_0RE0RD_1RF0RC_0LA1LC_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2371_05 : ~halts (TM_from_str "1RB1RF_0RC0RE_1LD1RC_1LB0LA_1LF0LD_1LG0LB_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0LE_1RD1LC_1RB0RA_1RF0RD_1RG0RB_---1RE") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2371_06 : ~halts (TM_from_str "1RB1RF_0RC0RG_1RD1RC_1RE1RA_0LF---_1LA1LG_0LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0LG_1LD1LC_1LE1LA_0RF---_1RA1RG_0RA0RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2371_07 : ~halts (TM_from_str "1RB1RF_0RC1RG_1RD1RB_0RE---_0LF1LF_1LA1LE_1RF0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC1LG_1LD1LB_0LE---_0RF1RF_1RA1RE_1LF0LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2371_08 : ~halts (TM_from_str "1RB1RF_1LB0LC_1LD0RA_1LE1RG_0RF0LG_1LA1RA_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RB0RC_1RD0LA_1RE1LG_0LF0RG_1RA1LA_---0RB") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2371_09 : ~halts (TM_from_str "1RB1RF_1LB0RC_1LE0LD_1LC1LG_1RA1LC_---0RA_0LD1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RB0LC_1RE0RD_1RC1RG_1LA1RC_---0LA_0RD1RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2371_10 : ~halts (TM_from_str "1RB1RF_1LC---_0RE1LD_0LE0LF_1RC0LD_1RG1RG_0RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC---_0LE1RD_0RE0RF_1LC0RD_1LG1LG_0LA0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2371_11 : ~halts (TM_from_str "1RB1RF_1LC---_1LB0RD_1LE1LD_1RA0LD_1LG0RC_0LB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC---_1RB0LD_1RE1RD_1LA0RD_1RG0LC_0RB0LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2371_12 : ~halts (TM_from_str "1RB1RF_1LC---_1LE1LD_1LC0LC_0RA0LA_0RG1RE_1RD0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC---_1RE1RD_1RC0RC_0LA0RA_0LG1LE_1LD0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2371_13 : ~halts (TM_from_str "1RB1RF_1LC---_1RE1LD_0LC0LG_0LA0LC_0RA0RE_1RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC---_1LE1RD_0RC0RG_0RA0RC_0LA0LE_1LB0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2371_14 : ~halts (TM_from_str "1RB1RF_1LC0LA_0LD0LC_0RE1LB_1RE0RB_0RG---_1RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RA_0RD0RC_0LE1RB_1LE0LB_0LG---_1LA0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2371_15 : ~halts (TM_from_str "1RB1RF_1LC0LA_0LD0LC_1RD1LE_---0LA_0RG0LG_1LF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RA_0RD0RC_1LD1RE_---0RA_0LG0RG_1RF1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2371_16 : ~halts (TM_from_str "1RB1RF_1LC0LA_0LD0LC_1RE1LB_1RD1RC_0RG---_1LF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RA_0RD0RC_1LE1RB_1LD1LC_0LG---_1RF1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2371_17 : ~halts (TM_from_str "1RB1RF_1LC0LC_1RD0LB_0RA0LE_1RC0RF_1RE0RG_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RC_1LD0RB_0LA0RE_1LC0LF_1LE0LG_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2371_18 : ~halts (TM_from_str "1RB1RF_1LC0RA_1LA1LD_0RE0LE_1RG0LB_1RB1RD_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LA_1RA1RD_0LE0RE_1LG0RB_1LB1LD_1RC---") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2371_19 : ~halts (TM_from_str "1RB1RF_1LC0RA_1LE1LD_0LC1RB_1RD0RF_0RG0LB_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LA_1RE1RD_0RC1LB_1LD0LF_0LG0RB_---1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2371_20 : ~halts (TM_from_str "1RB1RF_1LC0RC_1RD0LC_1LE0RG_1LA0LF_1RA0LE_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LC_1LD0RC_1RE0LG_1RA0RF_1LA0RE_1LC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2371_21 : ~halts (TM_from_str "1RB1RF_1LC0RD_0LD1LB_1RA0LE_1LC1LG_0LB1RB_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LD_0RD1RB_1LA0RE_1RC1RG_0RB1LB_---1RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2371_22 : ~halts (TM_from_str "1RB1RF_1LC0RD_0RE0LD_1LB0LD_1RB1RA_0RC0RG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LD_0LE0RD_1RB0RD_1LB1LA_0LC0LG_0RD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2371_23 : ~halts (TM_from_str "1RB1RF_1LC0RE_---0LD_1LA1LG_1RA0LG_1LA0LB_1LE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LE_---0RD_1RA1RG_1LA0RG_1RA0RB_1RE0RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2371_24 : ~halts (TM_from_str "1RB1RF_1LC0RE_---1LD_1LE0LA_1RA1LG_1LG0LB_0LC0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LE_---1RD_1RE0RA_1LA1RG_1RG0RB_0RC0LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
