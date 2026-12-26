(* CTL7D_1911.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1911) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1911_00 : ~halts (TM_from_str "1RB1RF_1RC0LE_1RD1RA_1LB0LE_0LF0RC_1LB1RG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RE_1LD1LA_1RB0RE_0RF0LC_1RB1LG_0RD---") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1911_01 : ~halts (TM_from_str "1RB1RF_1RC0LE_1RD1RA_1LD0LE_0LF0RC_1LB1RG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RE_1LD1LA_1RD0RE_0RF0LC_1RB1LG_0RD---") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1911_02 : ~halts (TM_from_str "1RB1RF_1RC0LE_1RD1RG_1LB1RD_0LF0LD_1RA0RB_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RE_1LD1LG_1RB1LD_0RF0RD_1LA0LB_1LF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1911_03 : ~halts (TM_from_str "1RB1RF_1RC0LF_0RD1RA_1LE1LD_0LA0LD_0RE0LG_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RF_0LD1LA_1RE1RD_0RA0RD_0LE0RG_---1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1911_04 : ~halts (TM_from_str "1RB1RF_1RC0LF_1LD0LA_0LE0LD_1LF1LC_1RB1RG_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RF_1RD0RA_0RE0RD_1RF1RC_1LB1LG_0LF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1911_05 : ~halts (TM_from_str "1RB1RF_1RC0LF_1LD0LE_1RA0LC_1LC1LC_0RD1RG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RF_1RD0RE_1LA0RC_1RC1RC_0LD1LG_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1911_06 : ~halts (TM_from_str "1RB1RF_1RC0LF_1LD0LE_1RA0LC_1LC1LC_0RD1RG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RF_1RD0RE_1LA0RC_1RC1RC_0LD1LG_0LD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1911_07 : ~halts (TM_from_str "1RB1RF_1RC0LF_1LD0LG_0RA0LE_0LA1LC_0LG1RD_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RF_1RD0RG_0LA0RE_0RA1RC_0RG1LD_---1RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1911_08 : ~halts (TM_from_str "1RB1RF_1RC0LF_1LD0LG_0RA0LE_0LG1LC_0LG1RD_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RF_1RD0RG_0LA0RE_0RG1RC_0RG1LD_---1RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1911_09 : ~halts (TM_from_str "1RB1RF_1RC0LF_1LD1LD_1LE0LC_1RA0LD_0LF1RG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RF_1RD1RD_1RE0RC_1LA0RD_0RF1LG_0LE---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1911_10 : ~halts (TM_from_str "1RB1RF_1RC0LF_1LD1LD_1LE0LC_1RA0LD_0RE1RG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RF_1RD1RD_1RE0RC_1LA0RD_0LE1LG_0LE---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1911_11 : ~halts (TM_from_str "1RB1RF_1RC0LF_1LD1RA_0LA0LE_1LD1LE_0RD0LG_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RF_1RD1LA_0RA0RE_1RD1RE_0LD0RG_---1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1911_12 : ~halts (TM_from_str "1RB1RF_1RC0LG_0LD1LA_1LE1LD_1RA0LE_0RA1RF_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RG_0RD1RA_1RE1RD_1LA0RE_0LA1LF_---0RB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1911_13 : ~halts (TM_from_str "1RB1RF_1RC0LG_0LD1RA_1LE1LD_1RA0LE_0RA1LC_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RG_0RD1LA_1RE1RD_1LA0RE_0LA1RC_---0RB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1911_14 : ~halts (TM_from_str "1RB1RF_1RC0LG_0LD1RA_1LE1LD_1RA0LE_0RA1RF_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RG_0RD1LA_1RE1RD_1LA0RE_0LA1LF_---0RB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1911_15 : ~halts (TM_from_str "1RB1RF_1RC0LG_0LD1RF_1LE1LD_1RA0LE_0RA1RF_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RG_0RD1LF_1RE1RD_1LA0RE_0LA1LF_---0RB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1911_16 : ~halts (TM_from_str "1RB1RF_1RC0LG_0RD1RF_1RE---_0RF0RA_1LB1RF_1LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RG_0LD1LF_1LE---_0LF0LA_1RB1LF_1RA0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1911_17 : ~halts (TM_from_str "1RB1RF_1RC0LG_0RD1RF_1RE0RB_0LE1LB_1LG0RE_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RG_0LD1LF_1LE0LB_0RE1RB_1RG0LE_---0RA") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1911_18 : ~halts (TM_from_str "1RB1RF_1RC0LG_1LD0RB_---1LE_1RF0LB_0RG0RA_1LE1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RG_1RD0LB_---1RE_1LF0RB_0LG0LA_1RE1RC") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1911_19 : ~halts (TM_from_str "1RB1RF_1RC0LG_1LD0RE_1LE0LE_1RA1LC_---0RG_0LE0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RG_1RD0LE_1RE0RE_1LA1RC_---0LG_0RE0LC") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1911_20 : ~halts (TM_from_str "1RB1RF_1RC0LG_1LD0RF_1LF0LE_---1LC_1RB0RG_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RG_1RD0LF_1RF0RE_---1RC_1LB0LG_0RA1RG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1911_21 : ~halts (TM_from_str "1RB1RF_1RC0LG_1LD1LE_1RA0LC_0RA0LD_1RD---_0RC0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RG_1RD1RE_1LA0RC_0LA0RD_1LD---_0LC0LG") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1911_22 : ~halts (TM_from_str "1RB1RF_1RC0LG_1LD1RB_---1LE_1RF0LB_0LD0RA_1LD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RG_1RD1LB_---1RE_1LF0RB_0RD0LA_1RD1RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1911_23 : ~halts (TM_from_str "1RB1RF_1RC0LG_1RD0RA_0LE1LB_---0LF_1RA1LD_0LD1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RG_1LD0LA_0RE1RB_---0RF_1LA1RD_0RD1RD") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1911_24 : ~halts (TM_from_str "1RB1RF_1RC0LG_1RD1RE_1LE0LD_1RA0LD_0RE---_1LB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RG_1LD1LE_1RE0RD_1LA0RD_0LE---_1RB0RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
