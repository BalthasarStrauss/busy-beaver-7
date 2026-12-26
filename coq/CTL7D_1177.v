(* CTL7D_1177.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1177) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1177_00 : ~halts (TM_from_str "1RB1LE_1RC1RG_1LD0LE_1RF0RA_0LC0LC_0RC0RD_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LG_1RD0RE_1LF0LA_0RC0RC_0LC0LD_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1177_01 : ~halts (TM_from_str "1RB1LE_1RC1RG_1LD0LE_1RF1RA_0LC0LC_0LB0RD_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LG_1RD0RE_1LF1LA_0RC0RC_0RB0LD_0LC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1177_02 : ~halts (TM_from_str "1RB1LE_1RC1RG_1LD0LE_1RF1RA_0LC0LC_0RC0RD_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LG_1RD0RE_1LF1LA_0RC0RC_0LC0LD_0RD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1177_03 : ~halts (TM_from_str "1RB1LE_1RC1RG_1LD0LE_1RF1RA_0LC0LC_0RC0RD_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LG_1RD0RE_1LF1LA_0RC0RC_0LC0LD_0RE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1177_04 : ~halts (TM_from_str "1RB1LE_1RC1RG_1LD0LE_1RF1RA_0LC0LC_0RC0RD_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LG_1RD0RE_1LF1LA_0RC0RC_0LC0LD_0LC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1177_05 : ~halts (TM_from_str "1RB1LE_1RC1RG_1LD0LE_1RF1RA_0LC0LC_0RC0RD_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LG_1RD0RE_1LF1LA_0RC0RC_0LC0LD_0LF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1177_06 : ~halts (TM_from_str "1RB1LE_1RC1RG_1LD0LE_1RF1RA_0LC0LC_0RC0RD_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LG_1RD0RE_1LF1LA_0RC0RC_0LC0LD_1LC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1177_07 : ~halts (TM_from_str "1RB1LE_1RC1RG_1LD0LF_1LE1LD_1RF0LG_---0RA_1LD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LG_1RD0RF_1RE1RD_1LF0RG_---0LA_1RD0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1177_08 : ~halts (TM_from_str "1RB1LE_1RC1RG_1LD0LF_1LF0LE_0LA0LD_0RB1RF_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LG_1RD0RF_1RF0RE_0RA0RD_0LB1LF_0LC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1177_09 : ~halts (TM_from_str "1RB1LE_1RC1RG_1LD0RF_1LE0LD_0LF0LE_1RA0LA_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LG_1RD0LF_1RE0RD_0RF0RE_1LA0RA_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1177_10 : ~halts (TM_from_str "1RB1LE_1RC1RG_1RD0LB_1RE1RF_0LA1LD_---1LA_0RB1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LG_1LD0RB_1LE1LF_0RA1RD_---1RA_0LB1LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1177_11 : ~halts (TM_from_str "1RB1LE_1RC1RG_1RD0LF_1RE0LE_0LD0LA_1RB1LF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LG_1LD0RF_1LE0RE_0RD0RA_1LB1RF_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1177_12 : ~halts (TM_from_str "1RB1LE_1RC1RG_1RD0RB_1LA0LD_---1LF_0LD0LA_1RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LG_1LD0LB_1RA0RD_---1RF_0RD0RA_1LA0RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1177_13 : ~halts (TM_from_str "1RB1LE_1RC1RG_1RD0RB_1LE0RF_0LA1LD_---1LD_0RB1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LG_1LD0LB_1RE0LF_0RA1RD_---1RD_0LB1LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1177_14 : ~halts (TM_from_str "1RB1LE_1RC1RG_1RD0RB_1RE1RF_0LA1LD_---1LA_0RB1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LG_1LD0LB_1LE1LF_0RA1RD_---1RA_0LB1LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1177_15 : ~halts (TM_from_str "1RB1LE_1RC1RG_1RD1RD_1LA0LB_0LF0LA_1RA0LE_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LG_1LD1LD_1RA0RB_0RF0RA_1LA0RE_0LF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1177_16 : ~halts (TM_from_str "1RB1LF_0LB0RC_1LD0RA_0LE0LE_1LF0LG_1RC0LF_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RB0LC_1RD0LA_0RE0RE_1RF0RG_1LC0RF_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1177_17 : ~halts (TM_from_str "1RB1LF_0LB0RC_1LD0RA_0LE0LE_1LF0LG_1RC0LF_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RB0LC_1RD0LA_0RE0RE_1RF0RG_1LC0RF_0LF---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1177_18 : ~halts (TM_from_str "1RB1LF_0LB0RC_1LD0RA_0LE0LE_1LF1LG_1RC0LF_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RB0LC_1RD0LA_0RE0RE_1RF1RG_1LC0RF_0LB---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1177_19 : ~halts (TM_from_str "1RB1LF_0LB0RC_1LD1RC_1LE1LA_1LA0RG_0LG0LD_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RB0LC_1RD1LC_1RE1RA_1RA0LG_0RG0RD_---0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1177_20 : ~halts (TM_from_str "1RB1LF_0LB0RC_1RD---_0RE0RF_1LE1LC_1RG0LF_0LA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RB0LC_1LD---_0LE0LF_1RE1RC_1LG0RF_0RA1LA") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1177_21 : ~halts (TM_from_str "1RB1LF_0LB0RC_1RD0LC_1RE0LG_1LA0RB_0RD0LD_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RB0LC_1LD0RC_1LE0RG_1RA0LB_0LD0RD_0RA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1177_22 : ~halts (TM_from_str "1RB1LF_0LB0RC_1RD0LG_1RE0LG_1LA0RB_0RC0LD_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RB0LC_1LD0RG_1LE0RG_1RA0LB_0LC0RD_0RA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1177_23 : ~halts (TM_from_str "1RB1LF_0LB0RC_1RD0LG_1RE0LG_1LA0RB_0RD0LD_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RB0LC_1LD0RG_1LE0RG_1RA0LB_0LD0RD_0RA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1177_24 : ~halts (TM_from_str "1RB1LF_0LB0RC_1RD1LF_1RE0LG_1LA0RB_0RD0LD_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RB0LC_1LD1RF_1LE0RG_1RA0LB_0LD0RD_0RA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
