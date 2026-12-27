(* CTL7D_4486.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4486) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4486_00 : ~halts (TM_from_str "1RB---_0RC0RF_1LD0LG_1LE1LA_1RC0LE_0RF0RC_1LA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LF_1RD0RG_1RE1RA_1LC0RE_0LF0LC_1RA1RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4486_01 : ~halts (TM_from_str "1RB---_0RC1LE_0RD1RC_1LA0RE_1LF0LB_0LG1LB_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RE_0LD1LC_1RA0LE_1RF0RB_0RG1RB_1LE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4486_02 : ~halts (TM_from_str "1RB---_0RC1RD_0RD0RF_1LE1LG_0LE1RF_1LB0RD_0LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LD_0LD0LF_1RE1RG_0RE1LF_1RB0LD_0RA0RG") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4486_03 : ~halts (TM_from_str "1RB---_0RC1RG_1LD1LA_0LE0RB_0LE1LF_0LA0LF_1LD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LG_1RD1RA_0RE0LB_0RE1RF_0RA0RF_1RD0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4486_04 : ~halts (TM_from_str "1RB---_0RC1RG_1RD0LG_1LE0LG_1LG0LF_0LE0LD_1RC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LG_1LD0RG_1RE0RG_1RG0RF_0RE0RD_1LC1LA") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4486_05 : ~halts (TM_from_str "1RB---_1LC0LE_1LG1RD_1LE0LC_1LA1RF_0RF0RB_0RD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RE_1RG1LD_1RE0RC_1RA1LF_0LF0LB_0LD0RG") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4486_06 : ~halts (TM_from_str "1RB---_1LC0LE_1RE0RD_0RA1LA_1LB1RF_0RG0RA_0RC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RE_1LE0LD_0LA1RA_1RB1LF_0LG0LA_0LC0RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4486_07 : ~halts (TM_from_str "1RB---_1LC0LF_0LC1LD_1LE0LD_0RE1LF_1LA1RG_0RG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RF_0RC1RD_1RE0RD_0LE1RF_1RA1LG_0LG0LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4486_08 : ~halts (TM_from_str "1RB---_1LC0LG_1LE1RD_0RD0RB_0RF0LE_1LG0LC_1LA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RG_1RE1LD_0LD0LB_0LF0RE_1RG0RC_1RA1LF") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4486_09 : ~halts (TM_from_str "1RB---_1RC0LF_0RD0LE_1LE0LG_0LE1LB_0LA0LF_0RG0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RF_0LD0RE_1RE0RG_0RE1RB_0RA0RF_0LG0RB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4486_10 : ~halts (TM_from_str "1RB---_1RC0RG_1LD1LD_0LF1RE_1RB1LC_1RA0LC_0RE0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_1RD1RD_0RF1LE_1LB1RC_1LA0RC_0LE0LF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4486_11 : ~halts (TM_from_str "1RB0LA_1LC0LE_1LE0LD_0RC0LF_0RD1LA_1RG---_0RG1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RE_1RE0RD_0LC0RF_0LD1RA_1LG---_0LG1LC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4486_12 : ~halts (TM_from_str "1RB0LA_1LC0LG_1LA0LD_1RE---_0RE1RF_1LB0LC_0RC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RG_1RA0RD_1LE---_0LE1LF_1RB0RC_0LC1RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4486_13 : ~halts (TM_from_str "1RB0LA_1LC0RF_0LG1LD_1RE---_0RB0RF_0LC0LD_0RE1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LF_0RG1RD_1LE---_0LB0LF_0RC0RD_0LE1RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4486_14 : ~halts (TM_from_str "1RB0LA_1LC1LA_1LG0LD_1RE---_0RE1RF_1LF0LC_0RF0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1RA_1RG0RD_1LE---_0LE1LF_1RF0RC_0LF0LB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4486_15 : ~halts (TM_from_str "1RB0LA_1LC1RE_0LF1LD_1RB---_0LG0RB_0RG1LA_0RB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1LE_0RF1RD_1LB---_0RG0LB_0LG1RA_0LB0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4486_16 : ~halts (TM_from_str "1RB0LC_1RC---_1LD0RD_1LG0RE_0LA0RF_1LD1LB_0LE1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC---_1RD0LD_1RG0LE_0RA0LF_1RD1RB_0RE1RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4486_17 : ~halts (TM_from_str "1RB0LC_1RC0LE_0LD0RA_0RE1LC_1RF1LG_1RB0RF_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0RE_0RD0LA_0LE1RC_1LF1RG_1LB0LF_1RD---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4486_18 : ~halts (TM_from_str "1RB0LC_1RC1LE_1LD0LG_---0LE_1LA1RF_1RE0RA_1RB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1RE_1RD0RG_---0RE_1RA1LF_1LE0LA_1LB1RG") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4486_19 : ~halts (TM_from_str "1RB0LD_1RC1RC_1LA0RF_0LE1LD_1RB1LG_1RG0LE_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LC_1RA0LF_0RE1RD_1LB1RG_1LG0RE_---1RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4486_20 : ~halts (TM_from_str "1RB0LE_0RC0RB_1LD0LG_0LA1LF_1RC1LC_1LE---_1LG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LB_1RD0RG_0RA1RF_1LC1RC_1RE---_1RG0LA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4486_21 : ~halts (TM_from_str "1RB0LE_1LC1LG_0RF0LD_1LE0LC_0RE0RB_---1RG_1LB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1RG_0LF0RD_1RE0RC_0LE0LB_---1LG_1RB1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4486_22 : ~halts (TM_from_str "1RB0LE_1RC---_0LD0RF_1RE1LD_1LG0LF_1RB1RG_0RE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC---_0RD0LF_1LE1RD_1RG0RF_1LB1LG_0LE0RA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4486_23 : ~halts (TM_from_str "1RB0LF_0LC1LE_1RD1LC_---1RE_1LA0RC_0LG1LF_0RE1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC1RE_1LD1RC_---1LE_1RA0LC_0RG1RF_0LE1RB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4486_24 : ~halts (TM_from_str "1RB0LG_1LC1LC_0LF1RD_0RD0RE_1RF---_1LA0LC_0LG1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1RC_0RF1LD_0LD0LE_1LF---_1RA0RC_0RG1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
