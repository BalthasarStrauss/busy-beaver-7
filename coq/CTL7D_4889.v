(* CTL7D_4889.v — 14 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4889) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4889_00 : ~halts (TM_from_str "1RB1RG_1LC0RG_1RG1LD_1LE0LB_1LF0RD_1RB---_0LD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LG_1LG1RD_1RE0RB_1RF0LD_1LB---_0RD1LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4889_01 : ~halts (TM_from_str "1RB1RG_1LC1RA_0LE0LD_1LB0LC_0RF---_1RG0RC_1RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LA_0RE0RD_1RB0RC_0LF---_1LG0LC_1LA0LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4889_02 : ~halts (TM_from_str "1RB1RG_1LC1RA_0LE0LD_1LB0LC_0RF---_1RG0RF_1RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LA_0RE0RD_1RB0RC_0LF---_1LG0LF_1LA0LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4889_03 : ~halts (TM_from_str "1RB1RG_1LC1RE_1LF0LD_0RE1LB_0LC---_0RA0LB_1RF0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LE_1RF0RD_0LE1RB_0RC---_0LA0RB_1LF0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4889_04 : ~halts (TM_from_str "1RB1RG_1LC1RF_1RA1LD_1RE1LG_---1RB_1LD0RC_0LC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LF_1LA1RD_1LE1RG_---1LB_1RD0LC_0RC0LD") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4889_05 : ~halts (TM_from_str "1RB1RG_1LC1RF_1RE1LD_0LB0LC_1LA0RC_0RE---_1LE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LF_1LE1RD_0RB0RC_1RA0LC_0LE---_1RE1RG") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4889_06 : ~halts (TM_from_str "1RB1RG_1RC---_0LD1LC_1LD1RE_1LF0LE_0RD1RA_0RF1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC---_0RD1RC_1RD1LE_1RF0RE_0LD1LA_0LF1LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4889_07 : ~halts (TM_from_str "1RB1RG_1RC0LA_1LD0RB_---0LE_1LF0RE_1LA0LC_1RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RA_1RD0LB_---0RE_1RF0LE_1RA0RC_1LB0RD") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4889_08 : ~halts (TM_from_str "1RB1RG_1RC0LD_0LD1RA_1RF1LE_0LD1LD_0RB0RD_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RD_0RD1LA_1LF1RE_0RD1RD_0LB0LD_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4889_09 : ~halts (TM_from_str "1RB1RG_1RC0LE_1RD1RA_0LE1LE_1RF1LD_0RB0RC_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RE_1LD1LA_0RE1RE_1LF1RD_0LB0LC_---1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4889_10 : ~halts (TM_from_str "1RB1RG_1RC0RA_1RD1RE_1LE0RB_1LF0LD_1RC1LE_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LA_1LD1LE_1RE0LB_1RF0RD_1LC1RE_1LC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4889_11 : ~halts (TM_from_str "1RB1RG_1RC0RD_0LD0RB_1RF0LE_1LD0LF_1LE0RA_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LD_0RD0LB_1LF0RE_1RD0RF_1RE0LA_1LF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4889_12 : ~halts (TM_from_str "1RB1RG_1RC1LB_0LD0RG_1RF1LE_---1LD_1RA1LA_1RF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1RB_0RD0LG_1LF1RE_---1RD_1LA1RA_1LF0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4889_13 : ~halts (TM_from_str "1RB1RG_1RC1RG_1RD---_1LE0RE_0LF0LE_1LA1LF_0RB1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1LG_1LD---_1RE0LE_0RF0RE_1RA1RF_0LB1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
