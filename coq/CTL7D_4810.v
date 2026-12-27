(* CTL7D_4810.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4810) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4810_00 : ~halts (TM_from_str "1RB0LF_0RC0RG_0RD1RB_1RE---_1LA1RE_1LE1LF_0RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LG_0LD1LB_1LE---_1RA1LE_1RE1RF_0LA1LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4810_01 : ~halts (TM_from_str "1RB0LF_0RC1RA_1LC1LD_0RE0LG_---1RB_0LA1LF_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LA_1RC1RD_0LE0RG_---1LB_0RA1RF_---0LC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4810_02 : ~halts (TM_from_str "1RB0LF_0RC1RD_1LD1RB_1LE0RA_1RG1LF_0LE0LC_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LD_1RD1LB_1RE0LA_1LG1RF_0RE0RC_0LC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4810_03 : ~halts (TM_from_str "1RB0LF_1LB1RC_0RE0LD_---1RE_1LF1RE_1LG1LA_0RB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RB1LC_0LE0RD_---1LE_1RF1LE_1RG1RA_0LB0RC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4810_04 : ~halts (TM_from_str "1RB0LF_1LC0LA_1RE1RD_1LF1RC_1LD0RG_0LA1LA_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0RA_1LE1LD_1RF1LC_1RD0LG_0RA1RA_0LF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4810_05 : ~halts (TM_from_str "1RB0LF_1LC0RA_---1LD_0LE0LC_1LA1LG_1RA1LG_0LA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LA_---1RD_0RE0RC_1RA1RG_1LA1RG_0RA1RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4810_06 : ~halts (TM_from_str "1RB0LF_1LC0RA_---1LD_0LE0LC_1LA1LG_1RA1RD_0LA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LA_---1RD_0RE0RC_1RA1RG_1LA1LD_0RA1RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4810_07 : ~halts (TM_from_str "1RB0LF_1LC0RD_---1RD_1LF1RE_1LA1RA_1RG0LD_1RC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LD_---1LD_1RF1LE_1RA1LA_1LG0RD_1LC0LF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4810_08 : ~halts (TM_from_str "1RB0LF_1LC0RF_0RD0LB_1RC0LE_1LD1RE_1RG---_0RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LF_0LD0RB_1LC0RE_1RD1LE_1LG---_0LA0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4810_09 : ~halts (TM_from_str "1RB0LF_1LC1RD_0RB1LD_0RE0LG_1LF1RE_1LC1LA_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LD_0LB1RD_0LE0RG_1RF1LE_1RC1RA_---1LE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4810_10 : ~halts (TM_from_str "1RB0LF_1LC1RF_1RD0LC_1LE---_1LA1LE_1RA0RG_1LB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LF_1LD0RC_1RE---_1RA1RE_1LA0LG_1RB0LE") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4810_11 : ~halts (TM_from_str "1RB0LF_1RC0LA_1LD0RB_1LF0LE_1LG1RD_0RA0LD_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0RA_1RD0LB_1RF0RE_1RG1LD_0LA0RD_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4810_12 : ~halts (TM_from_str "1RB0LF_1RC0LA_1RD---_1RE0RA_1LF1RG_0LA1LA_1RD1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0RA_1LD---_1LE0LA_1RF1LG_0RA1RA_1LD1LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4810_13 : ~halts (TM_from_str "1RB0LF_1RC0LA_1RD1RE_1RE0RG_1LF1RC_0LA1LA_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0RA_1LD1LE_1LE0LG_1RF1LC_0RA1RA_0LF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4810_14 : ~halts (TM_from_str "1RB0LF_1RC0LA_1RD1RE_1RE0RG_1LF1RC_0LA1LA_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0RA_1LD1LE_1LE0LG_1RF1LC_0RA1RA_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4810_15 : ~halts (TM_from_str "1RB0LF_1RC0LD_1LD1RG_1RE1LB_1RA0RA_---1LD_1RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0RD_1RD1LG_1LE1RB_1LA0LA_---1RD_1LA0LD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4810_16 : ~halts (TM_from_str "1RB0LF_1RC0LF_0LD0LG_1LE1LD_0RF1LC_0RA1RF_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0RF_0RD0RG_1RE1RD_0LF1RC_0LA1LF_---0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4810_17 : ~halts (TM_from_str "1RB0LF_1RC0LF_0RD1RB_1LE0RE_1LB---_1LG0RB_0LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0RF_0LD1LB_1RE0LE_1RB---_1RG0LB_0RA0RG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4810_18 : ~halts (TM_from_str "1RB0LF_1RC0RA_0LD1RD_0RG1RE_1LF---_1LA0LA_0RE1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_0RD1LD_0LG1LE_1RF---_1RA0RA_0LE1LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4810_19 : ~halts (TM_from_str "1RB0LF_1RC0RA_0LD1RD_1RG1RE_1LF---_1LA0LA_0LG0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_0RD1LD_1LG1LE_1RF---_1RA0RA_0RG0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4810_20 : ~halts (TM_from_str "1RB0LF_1RC0RA_0RD0RF_0RE---_1LF0LC_1LA1LG_0LE1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_0LD0LF_0LE---_1RF0RC_1RA1RG_0RE1RA") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4810_21 : ~halts (TM_from_str "1RB0LF_1RC0RC_1LD---_1RG0RE_1LA0LE_1RG0RD_1LE0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LC_1RD---_1LG0LE_1RA0RE_1LG0LD_1RE0LD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4810_22 : ~halts (TM_from_str "1RB0LF_1RC0RD_0LD1RA_---1LE_0LF1LE_1RG1LF_0RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LD_0RD1LA_---1RE_0RF1RE_1LG1RF_0LA0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4810_23 : ~halts (TM_from_str "1RB0LF_1RC0RD_1LD0LE_0RA1LC_0LC0RA_0RG1RE_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LD_1RD0RE_0LA1RC_0RC0LA_0LG1LE_1LF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4810_24 : ~halts (TM_from_str "1RB0LF_1RC0RD_1RD---_1RE0RG_1LA0RD_0LA1LE_0LC1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LD_1LD---_1LE0LG_1RA0LD_0RA1RE_0RC1LC") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
