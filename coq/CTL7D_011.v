(* CTL7D_011.v — 10 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 11) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_011_00 : ~halts (TM_from_str "1RB1LA_0RC0LE_1RD1RA_1RE0LB_1LF1RG_1LF0LA_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0RE_1LD1LA_1LE0RB_1RF1LG_1RF0RA_0LF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_011_01 : ~halts (TM_from_str "1RB1LA_1LC0RA_1LD1LC_1RE0LG_---1LF_1RC0LG_1LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_1RD1RC_1LE0RG_---1RF_1LC0RG_1RA0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_011_02 : ~halts (TM_from_str "1RB1LA_1RC0LD_0LA1LD_1RE1LC_1RF0RF_1RB0RG_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0RD_0RA1RD_1LE1RC_1LF0LF_1LB0LG_---0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_011_03 : ~halts (TM_from_str "1RB1LA_1RC0LD_1LA0RB_1RB0LE_1RA1LF_0LC0LG_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0RD_1RA0LB_1LB0RE_1LA1RF_0RC0RG_---1RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_011_04 : ~halts (TM_from_str "1RB1LA_1RC0LD_1LA0RE_---1RE_1LF0RG_1RC0LA_1RD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0RD_1RA0LE_---1LE_1RF0LG_1LC0RA_1LD1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 3)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_011_05 : ~halts (TM_from_str "1RB1LC_0LA1LG_0RC1RD_1RE0LF_1RA0RA_0LC1LD_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1RG_0LC1LD_1LE0RF_1LA0LA_0RC1RD_---1RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_011_06 : ~halts (TM_from_str "1RB1LC_1LA0LC_0RD1LE_0RE1RD_1RF0LB_1RB1LG_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0RC_0LD1RE_0LE1LD_1LF0RB_1LB1RG_---0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_011_07 : ~halts (TM_from_str "1RB1LC_1LA1RE_1LD1LD_1LE1LA_1RF1RG_1LG0RE_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LE_1RD1RD_1RE1RA_1LF1LG_1RG0LE_---0RD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_011_08 : ~halts (TM_from_str "1RB1LC_1RC0RE_0LA0RD_0RG1LA_1RF1RC_1LA1LF_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0LE_0RA0LD_0LG1RA_1LF1LC_1RA1RF_---1RA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_011_09 : ~halts (TM_from_str "1RB1LD_0RC0RE_0RD---_1LE1LG_1LF0RB_0LF1RA_1RA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0LE_0LD---_1RE1RG_1RF0LB_0RF1LA_1LA1RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
