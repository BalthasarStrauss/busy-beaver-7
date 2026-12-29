(* CTL7D_6236.v — 16 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6236) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6236_00 : ~halts (TM_from_str "1RB1RA_1RC1LG_1LD1LG_1RC0LE_1LF0LD_0RG0LB_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC1RG_1RD1RG_1LC0RE_1RF0RD_0LG0RB_---0LA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6236_01 : ~halts (TM_from_str "1RB1RB_1LC0RE_1LG1RD_1RA1LD_1LF0RB_0LC1LA_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC0LE_1RG1LD_1LA1RD_1RF0LB_0RC1RA_1RE---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6236_02 : ~halts (TM_from_str "1RB1RC_0LA1LD_1RD1RA_1LE1LD_0RF0LE_1RC0RG_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RA1RD_1LD1LA_1RE1RD_0LF0RE_1LC0LG_---1LF") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6236_03 : ~halts (TM_from_str "1RB1RC_1LC1RF_1LD0LB_0LE1LC_0RF0RG_1LE0RA_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1LF_1RD0RB_0RE1RC_0LF0LG_1RE0LA_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6236_04 : ~halts (TM_from_str "1RB1RD_0LB1LC_0LD0LE_0RA1LF_0RD---_1RD0LG_1RD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0RB1RC_0RD0RE_0LA1RF_0LD---_1LD0RG_1LD0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6236_05 : ~halts (TM_from_str "1RB1RD_0LC1LE_1LD1RD_1LB1RF_1RF1RG_---1RA_1LC0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0RC1RE_1RD1LD_1RB1LF_1LF1LG_---1LA_1RC0LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6236_06 : ~halts (TM_from_str "1RB1RD_1LC0LF_0LG1RA_1LE0RE_1LF0RD_1LB1RE_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RF_0RG1LA_1RE0LE_1RF0LD_1RB1LE_0RF---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6236_07 : ~halts (TM_from_str "1RB1RD_1LC1RA_1RB0LD_0RE0LF_1RA---_1LA0LG_0LC1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LA_1LB0RD_0LE0RF_1LA---_1RA0RG_0RC1RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6236_08 : ~halts (TM_from_str "1RB1RD_1LC1RE_0LC1RA_1LE---_0RF0RE_0RB0LG_1LG1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LE_0RC1LA_1RE---_0LF0LE_0LB0RG_1RG1RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6236_09 : ~halts (TM_from_str "1RB1RD_1RC0LC_1LC1LA_---0RE_0RG0RF_0RB0RF_0LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RC_1RC1RA_---0LE_0LG0LF_0LB0LF_0RG1LA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6236_10 : ~halts (TM_from_str "1RB1RD_1RC0LF_1LC1RA_1RE0RB_0LF---_0RA1LG_0LB1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RF_1RC1LA_1LE0LB_0RF---_0LA1RG_0RB1RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6236_11 : ~halts (TM_from_str "1RB1RD_1RC0LF_1RD1RA_1RE0RB_0LF---_0RA1LG_0LB1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RF_1LD1LA_1LE0LB_0RF---_0LA1RG_0RB1RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6236_12 : ~halts (TM_from_str "1RB1RE_0RC0RF_0LD1RF_1LE0LB_1RA0LC_1RG---_1LD0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0LF_0RD1LF_1RE0RB_1LA0RC_1LG---_1RD0LF") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6236_13 : ~halts (TM_from_str "1RB1RE_1LC0RG_1LD1LD_0RE1LF_0RB1RA_---0LG_1LB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LG_1RD1RD_0LE1RF_0LB1LA_---0RG_1RB0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6236_14 : ~halts (TM_from_str "1RB1RF_1LC0RA_1RE0LD_1LE1LF_1RA1LB_1RF1LG_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LA_1LE0RD_1RE1RF_1LA1RB_1LF1RG_---0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6236_15 : ~halts (TM_from_str "1RB1RF_1RC0LG_1LD1LA_---0LE_0LE1RB_0RB0RF_1LG0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RG_1RD1RA_---0RE_0RE1LB_0LB0LF_1RG0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
