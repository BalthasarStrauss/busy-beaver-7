(* CTL7D_4679.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4679) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4679_00 : ~halts (TM_from_str "1RB0LG_0RC0RA_1RD1RA_1LE0LC_0RF1LD_---1RC_1LG1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LA_1LD1LA_1RE0RC_0LF1RD_---1LC_1RG1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4679_01 : ~halts (TM_from_str "1RB0LG_1LC1LF_---1LD_1RE0LF_1RF1RD_1LA0RE_1LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1RF_---1RD_1LE0RF_1LF1LD_1RA0LE_1RA0RB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4679_02 : ~halts (TM_from_str "1RB0LG_1LC1RA_---0LD_1LE0LE_1RF0LC_0RD1LG_0RA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LA_---0RD_1RE0RE_1LF0RC_0LD1RG_0LA1RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4679_03 : ~halts (TM_from_str "1RB0LG_1RC1LF_1LD0RE_0RE0LD_1LB1RE_1LA0LB_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1RF_1RD0LE_0LE0RD_1RB1LE_1RA0RB_---1RC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4679_04 : ~halts (TM_from_str "1RB0LG_1RC1RF_1LD1LC_1RF0LE_---0LD_1LA1RA_0RB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LF_1RD1RC_1LF0RE_---0RD_1RA1LA_0LB1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4679_05 : ~halts (TM_from_str "1RB0RA_1LC0RB_1LE0RD_0LF1LA_0LC0LD_1RA1LG_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0LB_1RE0LD_0RF1RA_0RC0RD_1LA1RG_0RF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4679_06 : ~halts (TM_from_str "1RB0RA_1LC0RG_---1RD_1LB0LE_0RA1LF_0LG1LD_1LE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0LG_---1LD_1RB0RE_0LA1RF_0RG1RD_1RE1LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4679_07 : ~halts (TM_from_str "1RB0RB_0LC0LF_1RD1LD_1RA1LE_---1LC_1LG1LF_0RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0RC0RF_1LD1RD_1LA1RE_---1RC_1RG1RF_0LA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4679_08 : ~halts (TM_from_str "1RB0RB_0RC1LD_1LD1RC_1LE1LF_---0RD_0LA0LG_1LF1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC1RD_1RD1LC_1RE1RF_---0LD_0RA0RG_1RF1RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4679_09 : ~halts (TM_from_str "1RB0RB_1LC1RE_1LD1LC_1RA1RG_---0LF_0RG1LF_1RD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LE_1RD1RC_1LA1LG_---0RF_0LG1RF_1LD0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4679_10 : ~halts (TM_from_str "1RB0RC_0RC---_1LD0LE_1LE1LA_0RG0LF_0RF1LC_1RD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC---_1RD0RE_1RE1RA_0LG0RF_0LF1RC_1LD1LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4679_11 : ~halts (TM_from_str "1RB0RC_1LC---_1RD1RA_1LE1RC_1RF0LE_1LG0RD_0LD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC---_1LD1LA_1RE1LC_1LF0RE_1RG0LD_0RD0RG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4679_12 : ~halts (TM_from_str "1RB0RC_1LC1RA_1LA0LD_0RA1LE_1LF0LC_0LB0LG_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LA_1RA0RD_0LA1RE_1RF0RC_0RB0RG_---1RA") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4679_13 : ~halts (TM_from_str "1RB0RD_0LC1LB_1LD1LC_1RA1RE_1RF0LE_1RD0RG_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0RC1RB_1RD1RC_1LA1LE_1LF0RE_1LD0LG_---0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4679_14 : ~halts (TM_from_str "1RB0RD_0LC1RA_---1LA_1RA1LE_0LD0LF_0LC0LG_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0RC1LA_---1RA_1LA1RE_0RD0RF_0RC0RG_1RD1LG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4679_15 : ~halts (TM_from_str "1RB0RD_0RC1LF_0LD---_1RE1LD_1LB1RG_0RE0LD_1RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC1RF_0RD---_1LE1RD_1RB1LG_0LE0RD_1LA0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4679_16 : ~halts (TM_from_str "1RB0RD_0RC1RG_1LC1RA_0RF0RE_0RD0LC_1LF1LA_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC1LG_1RC1LA_0LF0LE_0LD0RC_1RF1RA_---1LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4679_17 : ~halts (TM_from_str "1RB0RD_1RC1RA_1LA0RE_0LG0LE_1LF1LA_0RB0LD_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1LA_1RA0LE_0RG0RE_1RF1RA_0LB0RD_0RC---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4679_18 : ~halts (TM_from_str "1RB0RD_1RC1RB_1LD1RA_0RE0LE_1RA0LF_0LG0LD_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1LB_1RD1LA_0LE0RE_1LA0RF_0RG0RD_1RE---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4679_19 : ~halts (TM_from_str "1RB0RD_1RC1RG_1RD0RE_1LA0LE_0RF1LD_1LE1RF_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1LG_1LD0LE_1RA0RE_0LF1RD_1RE1LF_---1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4679_20 : ~halts (TM_from_str "1RB0RE_1LC1RA_1LC0LD_1LE0LC_1LF1RG_0RB---_1LE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LA_1RC0RD_1RE0RC_1RF1LG_0LB---_1RE0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4679_21 : ~halts (TM_from_str "1RB0RE_1LC1RD_1LD0LC_1RA0LF_0RF0RG_0LA0RD_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LD_1RD0RC_1LA0RF_0LF0LG_0RA0LD_1RD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4679_22 : ~halts (TM_from_str "1RB0RE_1LC1RE_1LD0LC_1LA1LF_1LC0RA_1LG0LB_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LE_1RD0RC_1RA1RF_1RC0LA_1RG0RB_---0RC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4679_23 : ~halts (TM_from_str "1RB0RE_1LC1RF_0RD0LC_1RA1RD_0LF1RG_1LD1LF_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LF_0LD0RC_1LA1LD_0RF1LG_1RD1RF_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4679_24 : ~halts (TM_from_str "1RB0RF_0RC---_1RD0RA_0RE1RE_1LF1RC_1LG1LF_1RE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC---_1LD0LA_0LE1LE_1RF1LC_1RG1RF_1LE0RG") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
