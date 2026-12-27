(* CTL7D_4981.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4981) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4981_00 : ~halts (TM_from_str "1RB1LA_1RC0RG_0RD---_1LE0LE_1LF0LE_1LA1LE_0LB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LG_0LD---_1RE0RE_1RF0RE_1RA1RE_0RB0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4981_01 : ~halts (TM_from_str "1RB1LA_1RC1LD_1LB0LE_1LG0LA_0LD1RF_0RE1RE_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1RD_1RB0RE_1RG0RA_0RD1LF_0LE1LE_---1RC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4981_02 : ~halts (TM_from_str "1RB1LB_0LC0LA_1RD0LB_1RE1RF_1LF1RG_1LA1RD_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RC0RA_1LD0RB_1LE1LF_1RF1LG_1RA1LD_0LC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4981_03 : ~halts (TM_from_str "1RB1LB_0LC1LD_0RE0LD_0LB1LB_1RF1LE_1RA0RG_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RC1RD_0LE0RD_0RB1RB_1LF1RE_1LA0LG_---1LE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4981_04 : ~halts (TM_from_str "1RB1LB_0LC1RF_1RD0LD_1LE1LG_1LA1LD_---0RG_0RC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RC1LF_1LD0RD_1RE1RG_1RA1RD_---0LG_0LC1LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4981_05 : ~halts (TM_from_str "1RB1LB_0RC0LC_0RD0LA_1LE0LB_1LF---_1LG0LD_0LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0RC_0LD0RA_1RE0RB_1RF---_1RG0RD_0RA0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4981_06 : ~halts (TM_from_str "1RB1LB_0RC0LC_0RD0LA_1LE0LB_1LF---_1LG0LD_0LA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0RC_0LD0RA_1RE0RB_1RF---_1RG0RD_0RA1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4981_07 : ~halts (TM_from_str "1RB1LB_1LA1LC_1LE1RD_0LG0RC_1LF0LD_0RA0LE_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RA1RC_1RE1LD_0RG0LC_1RF0RD_0LA0RE_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4981_08 : ~halts (TM_from_str "1RB1LB_1LC0LA_---0LD_1LE0LB_1RF1RG_0RG0RE_1LA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0RA_---0RD_1RE0RB_1LF1LG_0LG0LE_1RA1LE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4981_09 : ~halts (TM_from_str "1RB1LB_1LC0LC_1LD1LB_1RE0RF_1LC1RD_0RG1RE_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0RC_1RD1RB_1LE0LF_1RC1LD_0LG1LE_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4981_10 : ~halts (TM_from_str "1RB1LB_1LC0LD_1LA0LC_---0LE_1RE1LF_1LC1RG_1LE0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0RD_1RA0RC_---0RE_1LE1RF_1RC1LG_1RE0LF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4981_11 : ~halts (TM_from_str "1RB1LB_1LC0LF_---0LD_1LE0LG_1RF1RE_1LD0RE_1RB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0RF_---0RD_1RE0RG_1LF1LE_1RD0LE_1LB1RA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4981_12 : ~halts (TM_from_str "1RB1LB_1LC0LF_1RD0LB_1LA0RE_1RD1RF_1LG1RD_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0RF_1LD0RB_1RA0LE_1LD1LF_1RG1LD_---1RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4981_13 : ~halts (TM_from_str "1RB1LB_1LC0RE_---0LD_1LA0LG_1RF0RD_0RA1RE_1LD1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0LE_---0RD_1RA0RG_1LF0LD_0LA1LE_1RD1LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4981_14 : ~halts (TM_from_str "1RB1LB_1LC0RG_1LD0LC_0RE0LA_1LG1RF_1RE---_1RB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0LG_1RD0RC_0LE0RA_1RG1LF_1LE---_1LB1RG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4981_15 : ~halts (TM_from_str "1RB1LB_1LC0RG_1LD0LC_1RE0LA_1LG1RF_1RE---_1RB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0LG_1RD0RC_1LE0RA_1RG1LF_1LE---_1LB1RA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4981_16 : ~halts (TM_from_str "1RB1LB_1LC1LA_0LF0LD_0RE0LC_1LA1RG_1RF0RE_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC1RA_0RF0RD_0LE0RC_1RA1LG_1LF0LE_---0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4981_17 : ~halts (TM_from_str "1RB1LB_1LC1LA_1RD0LB_1RB1RE_0LC0RF_1RG1RD_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC1RA_1LD0RB_1LB1LE_0RC0LF_1LG1LD_---0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4981_18 : ~halts (TM_from_str "1RB1LB_1LC1LE_1RG0LD_1LA0LG_1RF1LE_1LA0RE_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC1RE_1LG0RD_1RA0RG_1LF1RE_1RA0LE_---1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4981_19 : ~halts (TM_from_str "1RB1LB_1LC1RF_0LD1LD_1RE1LC_0RG1RA_0RC0LC_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC1LF_0RD1RD_1LE1RC_0LG1LA_0LC0RC_---1LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4981_20 : ~halts (TM_from_str "1RB1LB_1LC1RG_1RE1LD_0RA0LA_---1LF_0RC0LD_1RB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC1LG_1LE1RD_0LA0RA_---1RF_0LC0RD_1LB0LF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4981_21 : ~halts (TM_from_str "1RB1LB_1RC---_0LD0RF_1LE1LD_0LA0LC_1RC0RG_0LA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC---_0RD0LF_1RE1RD_0RA0RC_1LC0LG_0RA1RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4981_22 : ~halts (TM_from_str "1RB1LB_1RC0LA_0RD0LB_1RE0LB_1RF1RG_0LA1RD_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0RA_0LD0RB_1LE0RB_1LF1LG_0RA1LD_1RD---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4981_23 : ~halts (TM_from_str "1RB1LB_1RC0LE_1LD0RC_0LF0RE_0LG0RF_1LF0LA_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0RE_1RD0LC_0RF0LE_0RG0LF_1RF0RA_---1LC") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4981_24 : ~halts (TM_from_str "1RB1LB_1RC1LB_1LD0RB_---1LE_1RD1LF_1RE0LG_1LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC1RB_1RD0LB_---1RE_1LD1RF_1LE0RG_1RA0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
