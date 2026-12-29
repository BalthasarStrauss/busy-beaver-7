(* CTL7D_6328.v — 17 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6328) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6328_00 : ~halts (TM_from_str "1RB1RA_1RC0RB_1RD0LG_0RE---_1LF1LG_1LG0LA_1LE1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LB_1LD0RG_0LE---_1RF1RG_1RG0RA_1RE1RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6328_01 : ~halts (TM_from_str "1RB1RB_1RC0RB_1RD0RC_1LE1LD_0LG0LF_0LF1LA_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC0LB_1LD0LC_1RE1RD_0RG0RF_0RF1RA_1RF---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6328_02 : ~halts (TM_from_str "1RB1RC_1LC0LG_1RF1RD_0RE0RD_1RC1LG_0LE---_1LD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0RG_1LF1LD_0LE0LD_1LC1RG_0RE---_1RD1RA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6328_03 : ~halts (TM_from_str "1RB1RC_1LC0RD_1RE0LD_0RC1LD_1RF1RA_0LG---_1LB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LD_1LE0RD_0LC1RD_1LF1LA_0RG---_1RB1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6328_04 : ~halts (TM_from_str "1RB1RD_0LC0RD_1LA1LC_0RG1RE_1RA0LF_0RA1LF_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0RC0LD_1RA1RC_0LG1LE_1LA0RF_0LA1RF_---1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6328_05 : ~halts (TM_from_str "1RB1RD_1RC0LC_1LC1LA_0RG1RE_0LA0LF_0RB0LD_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RC_1RC1RA_0LG1LE_0RA0RF_0LB0RD_0LF---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6328_06 : ~halts (TM_from_str "1RB1RE_0LC1RD_0LF1RD_0RE---_1LC0RD_1LG1LA_0LB0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC1LD_0RF1LD_0LE---_1RC0LD_1RG1RA_0RB0LC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6328_07 : ~halts (TM_from_str "1RB1RE_0RC1LF_1LD0RD_0RA1RG_1LB1RD_0LB0LE_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC1RF_1RD0LD_0LA1LG_1RB1LD_0RB0RE_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6328_08 : ~halts (TM_from_str "1RB1RE_0RC1RG_1LD0LF_1RA0LC_0LD1RB_0RA1LC_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC1LG_1RD0RF_1LA0RC_0RD1LB_0LA1RC_1LD---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6328_09 : ~halts (TM_from_str "1RB1RE_1LC0RA_1LA0LD_1LE---_0LF1LF_0LC0RG_1RB1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LA_1RA0RD_1RE---_0RF1RF_0RC0LG_1LB1RE") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6328_10 : ~halts (TM_from_str "1RB1RF_0LC1RC_1LB1RD_1LE1RG_---1LA_1LC0RF_1RE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC1LC_1RB1LD_1RE1LG_---1RA_1RC0LF_1LE1LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6328_11 : ~halts (TM_from_str "1RB1RF_0RC0LD_1LD1LG_1LE1LA_1LC1RA_1RC0RF_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0RD_1RD1RG_1RE1RA_1RC1LA_1LC0LF_---0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6328_12 : ~halts (TM_from_str "1RB1RF_0RC0LE_1LD---_0LD1RA_1LE1RF_1LG0LA_0RB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0RE_1RD---_0RD1LA_1RE1LF_1RG0RA_0LB0LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6328_13 : ~halts (TM_from_str "1RB1RF_1LC1LG_0RA0LD_0RD1LE_1LB0LC_1RB1RF_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RG_0LA0RD_0LD1RE_1RB0RC_1LB1LF_---0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6328_14 : ~halts (TM_from_str "1RB1RF_1RC1RC_1RD0LG_1LE1LD_0RF0LE_1RA0RG_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1LC_1LD0RG_1RE1RD_0LF0RE_1LA0LG_---1LA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6328_15 : ~halts (TM_from_str "1RB1RG_1LC1RA_0RD0LC_1RE0LD_0RF0RE_1LA---_1LD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LA_0LD0RC_1LE0RD_0LF0LE_1RA---_1RD1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6328_16 : ~halts (TM_from_str "1RB1RG_1RC0RC_0LD0RF_1LC0LE_1LF0LB_1RA0LG_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LC_0RD0LF_1RC0RE_1RF0RB_1LA0RG_1RB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
