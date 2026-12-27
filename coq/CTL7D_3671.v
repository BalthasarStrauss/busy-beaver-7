(* CTL7D_3671.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3671) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3671_00 : ~halts (TM_from_str "1RB0RG_1LC0RF_1LD1LC_0RE0LB_---1RF_1RE0RA_1LG0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LF_1RD1RC_0LE0RB_---1LF_1LE0LA_1RG0RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3671_01 : ~halts (TM_from_str "1RB0RG_1LC0RG_1LE1LD_1LC---_1LF0LC_0RB0RE_1RF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LG_1RE1RD_1RC---_1RF0RC_0LB0LE_1LF1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3671_02 : ~halts (TM_from_str "1RB0RG_1LC1LB_1RF1RD_1RE1LD_0LB1LE_0RG1RF_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1RB_1LF1LD_1LE1RD_0RB1RE_0LG1LF_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3671_03 : ~halts (TM_from_str "1RB0RG_1LC1LC_0LD0LC_0RE0LB_1RF0LB_0RA1RD_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1RC_0RD0RC_0LE0RB_1LF0RB_0LA1LD_1RC---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3671_04 : ~halts (TM_from_str "1RB0RG_1LC1LG_1LD0LB_0RE0LF_1RA1RD_1RG1LE_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1RG_1RD0RB_0LE0RF_1LA1LD_1LG1RE_0LC---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3671_05 : ~halts (TM_from_str "1RB0RG_1LC1RA_0LE0LD_1LA0LB_1RF0LD_1RA---_1RF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LA_0RE0RD_1RA0RB_1LF0RD_1LA---_1LF1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3671_06 : ~halts (TM_from_str "1RB0RG_1LC1RA_1RD0LC_1RE0RF_0LA0RB_0LB0RE_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LA_1LD0RC_1LE0LF_0RA0LB_0RB0LE_0LF---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3671_07 : ~halts (TM_from_str "1RB0RG_1LC1RB_0LD0LC_1RE0LB_1RF---_1RG0RG_0RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LB_0RD0RC_1LE0RB_1LF---_1LG0LG_0LA1LD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3671_08 : ~halts (TM_from_str "1RB0RG_1LC1RD_0LD0LC_0LE1LA_1RF1RA_1RE0RB_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LD_0RD0RC_0RE1RA_1LF1LA_1LE0LB_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3671_09 : ~halts (TM_from_str "1RB0RG_1LC1RE_1LA0LD_0LB1LF_0LG1RA_---0LB_0LE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LE_1RA0RD_0RB1RF_0RG1LA_---0RB_0RE0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3671_10 : ~halts (TM_from_str "1RB0RG_1LC1RF_1RD0LC_1LE0RB_1LC0LE_1RA1RE_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LF_1LD0RC_1RE0LB_1RC0RE_1LA1LE_0LF---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3671_11 : ~halts (TM_from_str "1RB0RG_1LC1RF_1RD0LC_1LE0RE_1LA1LE_1RA0RD_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LF_1LD0RC_1RE0LE_1RA1RE_1LA0LD_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3671_12 : ~halts (TM_from_str "1RB0RG_1LC1RF_1RF0LD_1LE0LC_0LB0LD_1RA0RC_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LF_1LF0RD_1RE0RC_0RB0RD_1LA0LC_0LD---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3671_13 : ~halts (TM_from_str "1RB0RG_1LC1RG_0RE1LD_1LC0LD_1RA1RF_1RC1RF_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LG_0LE1RD_1RC0RD_1LA1LF_1LC1LF_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3671_14 : ~halts (TM_from_str "1RB0RG_1RC0LA_1LD0RB_0RA0LE_0LC1LF_0LE1RD_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RA_1RD0LB_0LA0RE_0RC1RF_0RE1LD_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3671_15 : ~halts (TM_from_str "1RB0RG_1RC0RC_1LD0RE_1RA0LC_1RF---_1LC0LD_0RF1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LC_1RD0LE_1LA0RC_1LF---_1RC0RD_0LF1LG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3671_16 : ~halts (TM_from_str "1RB0RG_1RC0RE_1RD0RA_1RE1LF_0LD0RC_0LA0LE_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LE_1LD0LA_1LE1RF_0RD0LC_0RA0RE_1RE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3671_17 : ~halts (TM_from_str "1RB0RG_1RC1LB_1LD1RA_1LE0LD_0LF1LE_1RG---_1RA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1RB_1RD1LA_1RE0RD_0RF1RE_1LG---_1LA1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3671_18 : ~halts (TM_from_str "1RB0RG_1RC1RA_1LD0LE_1RE1RE_1LF1LC_0LD1RB_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LA_1RD0RE_1LE1LE_1RF1RC_0RD1LB_0LF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3671_19 : ~halts (TM_from_str "1RB0RG_1RC1RF_1LD0LF_0LF0LE_---1LA_1RA1LG_1LD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LF_1RD0RF_0RF0RE_---1RA_1LA1RG_1RD0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3671_20 : ~halts (TM_from_str "1RB1LA_0LA0LC_1LD1RC_---1LE_1RF0LB_0RG1RF_1LB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RA0RC_1RD1LC_---1RE_1LF0RB_0LG1LF_1RB1LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3671_21 : ~halts (TM_from_str "1RB1LA_0LA0RC_1LD0RF_1LE1LG_1RA0LD_1LD1RB_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RA0LC_1RD0LF_1RE1RG_1LA0RD_1RD1LB_0LC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3671_22 : ~halts (TM_from_str "1RB1LA_0RC0LD_1LD1RC_0LE1LE_1RG1LF_1RA1LB_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0RD_1RD1LC_0RE1RE_1LG1RF_1LA1RB_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3671_23 : ~halts (TM_from_str "1RB1LA_0RC0LE_1RD0LA_0LE1RG_0LC1LF_1LB1LE_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0RE_1LD0RA_0RE1LG_0RC1RF_1RB1RE_---1LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3671_24 : ~halts (TM_from_str "1RB1LA_0RC0LF_1RD0LA_1LE0RB_---1LC_1LC0LG_1RC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0RF_1LD0RA_1RE0LB_---1RC_1RC0RG_1LC0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
