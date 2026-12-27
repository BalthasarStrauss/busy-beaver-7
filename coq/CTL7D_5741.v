(* CTL7D_5741.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5741) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5741_00 : ~halts (TM_from_str "1RB0RA_1LC0RE_1RA0LD_1LB1LF_0LC0RD_0RC1LG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0LE_1LA0RD_1RB1RF_0RC0LD_0LC1RG_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5741_01 : ~halts (TM_from_str "1RB0RA_1LC0RF_1RA0LD_0LE1LG_0RC1LB_1LG1RB_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0LF_1LA0RD_0RE1RG_0LC1RB_1RG1LB_1RE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5741_02 : ~halts (TM_from_str "1RB0RA_1LC0RG_1LA0LD_1LE0RD_1LF---_0LC0LE_0RA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0LG_1RA0RD_1RE0LD_1RF---_0RC0RE_0LA0LA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5741_03 : ~halts (TM_from_str "1RB0RA_1LC0RG_1LA0LD_1LE1LE_1LF---_0LC0LE_0RA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0LG_1RA0RD_1RE1RE_1RF---_0RC0RE_0LA0LA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5741_04 : ~halts (TM_from_str "1RB0RA_1LC1RC_1LA0LD_1LE0LG_1LF---_0LC0LE_1RC0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LC_1RA0RD_1RE0RG_1RF---_0RC0RE_1LC0LC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5741_05 : ~halts (TM_from_str "1RB0RA_1LC1RG_1LA0LD_1LE0RD_1LF---_0LC0LE_1LB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LG_1RA0RD_1RE0LD_1RF---_0RC0RE_1RB1RA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5741_06 : ~halts (TM_from_str "1RB0RA_1RC0RG_1LD1RF_1LB0LE_0RB0LD_1RC1LB_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC0LG_1RD1LF_1RB0RE_0LB0RD_1LC1RB_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5741_07 : ~halts (TM_from_str "1RB0RB_0LC0RE_0LA1LD_1LE0LC_1RA1LF_1LG0LA_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0RC0LE_0RA1RD_1RE0RC_1LA1RF_1RG0RA_0LA---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5741_08 : ~halts (TM_from_str "1RB0RB_0LC1RD_0RA1LD_1LE0RE_1RA0LF_1LC1LG_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0RC1LD_0LA1RD_1RE0LE_1LA0RF_1RC1RG_1RF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5741_09 : ~halts (TM_from_str "1RB0RB_0RC---_1LD1RC_0LA1LE_0LD0LF_0RG1LG_0LB1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC---_1RD1LC_0RA1RE_0RD0RF_0LG1RG_0RB1RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5741_10 : ~halts (TM_from_str "1RB0RB_0RC0LE_1LD1RC_0LA1LB_0LF1LG_0RG---_0LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC0RE_1RD1LC_0RA1RB_0RF1RG_0LG---_0RA0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5741_11 : ~halts (TM_from_str "1RB0RB_0RC0RB_1LD1RC_1RE1LF_1RC0LD_1LG1LE_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC0LB_1RD1LC_1LE1RF_1LC0RD_1RG1RE_1RA---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5741_12 : ~halts (TM_from_str "1RB0RB_0RC0RG_1RD0RE_1LC---_1LE1LF_0LF1RA_0RB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC0LG_1LD0LE_1RC---_1RE1RF_0RF1LA_0LB0LA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5741_13 : ~halts (TM_from_str "1RB0RB_0RC1LC_1LD1RC_0LA1LE_1LF0LG_0RC---_0RG1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC1RC_1RD1LC_0RA1RE_1RF0RG_0LC---_0LG1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5741_14 : ~halts (TM_from_str "1RB0RB_0RC1LC_1LD1RC_0RE1LE_1LG0LF_0RE1LA_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC1RC_1RD1LC_0LE1RE_1RG0RF_0LE1RA_0RA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5741_15 : ~halts (TM_from_str "1RB0RB_0RC1LC_1RD0LE_1LB1RC_0LA1LF_0LG1LB_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC1RC_1LD0RE_1RB1LC_0RA1RF_0RG1RB_0RA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5741_16 : ~halts (TM_from_str "1RB0RB_0RC1LD_1LB1RC_1RE0LE_0LA1LF_0LG1LB_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC1RD_1RB1LC_1LE0RE_0RA1RF_0RG1RB_---0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5741_17 : ~halts (TM_from_str "1RB0RB_0RC1LD_1LB1RC_1RE0LE_0LA1LF_1LG1LB_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC1RD_1RB1LC_1LE0RE_0RA1RF_1RG1RB_---0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5741_18 : ~halts (TM_from_str "1RB0RB_0RC1LF_1LD1RC_0LA1LE_1LA0LB_1LG1LD_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC1RF_1RD1LC_0RA1RE_1RA0RB_1RG1RD_1RE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5741_19 : ~halts (TM_from_str "1RB0RB_0RC1LF_1LD1RC_0LA1LE_1RC0LB_0LG1LD_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC1RF_1RD1LC_0RA1RE_1LC0RB_0RG1RD_0RC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5741_20 : ~halts (TM_from_str "1RB0RB_0RC1LG_1LB1RD_1LE1RC_---0LF_0LA0RA_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC1RG_1RB1LD_1RE1LC_---0RF_0RA0LA_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5741_21 : ~halts (TM_from_str "1RB0RB_0RC1RD_0RD0RF_1LE1RG_0LE0RA_1LF1LA_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC1LD_0LD0LF_1RE1LG_0RE0LA_1RF1RA_---0RF") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5741_22 : ~halts (TM_from_str "1RB0RB_1LC0LE_0RE1LD_1LB1LF_0RA1RA_1LG0LC_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0RE_0LE1RD_1RB1RF_0LA1LA_1RG0RC_---0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5741_23 : ~halts (TM_from_str "1RB0RB_1LC0RC_1LE1LD_0LE0LF_1RA1LB_---0RG_1RF1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0LC_1RE1RD_0RE0RF_1LA1RB_---0LG_1LF1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5741_24 : ~halts (TM_from_str "1RB0RB_1LC0RD_1LE1LD_1LC1RA_1LA0LF_1LA0LG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0LD_1RE1RD_1RC1LA_1RA0RF_1RA0RG_0RC---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
