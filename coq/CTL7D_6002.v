(* CTL7D_6002.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6002) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6002_00 : ~halts (TM_from_str "1RB1LC_0RC0RE_1LD0RG_0LD1RA_1LE0RF_---0RG_1RC0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC0LE_1RD0LG_0RD1LA_1RE0LF_---0LG_1LC0LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6002_01 : ~halts (TM_from_str "1RB1LC_1LA1RF_1LD0LA_1RE0RD_---0RB_0LG1RG_0LB1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LF_1RD0RA_1LE0LD_---0LB_0RG1LG_0RB1LB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6002_02 : ~halts (TM_from_str "1RB1LC_1RC0LA_0RD0RC_1LE1LF_0LE1RA_1LG---_1LF1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0RA_0LD0LC_1RE1RF_0RE1LA_1RG---_1RF1RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6002_03 : ~halts (TM_from_str "1RB1LC_1RC0RE_0LD0RD_0RF0LE_1LA1RE_0RG---_0RB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0LE_0RD0LD_0LF0RE_1RA1LE_0LG---_0LB1LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6002_04 : ~halts (TM_from_str "1RB1LC_1RC1LD_0RD0RC_1LE1LG_0LE1LF_1RC1RF_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1RD_0LD0LC_1RE1RG_0RE1RF_1LC1LF_1RA---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6002_05 : ~halts (TM_from_str "1RB1LC_1RC1LE_1LA0LD_1LE1LD_0RF1RG_---0RG_1RF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1RE_1RA0RD_1RE1RD_0LF1LG_---0LG_1LF1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6002_06 : ~halts (TM_from_str "1RB1LD_0RC0LA_1LA1RC_1LF0LE_1LC0RF_1LG0RF_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0RA_1RA1LC_1RF0RE_1RC0LF_1RG0LF_0RA---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6002_07 : ~halts (TM_from_str "1RB1LD_0RC1RE_1LD---_0RB0LG_0RF1RB_1LC1LA_1RC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LE_1RD---_0LB0RG_0LF1LB_1RC1RA_1LC0RF") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6002_08 : ~halts (TM_from_str "1RB1LD_1RC---_0LA1RB_0LC1LE_0RF0LD_1RG0RF_0LA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC---_0RA1LB_0RC1RE_0LF0RD_1LG0LF_0RA1LE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6002_09 : ~halts (TM_from_str "1RB1LD_1RC0RB_1RD0LG_1LE0LF_---0LA_0LG0RA_1RG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LB_1LD0RG_1RE0RF_---0RA_0RG0LA_1LG0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6002_10 : ~halts (TM_from_str "1RB1LD_1RC0RD_1LA1RC_0RB1LE_1RF0LA_0RE0LG_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LD_1RA1LC_0LB1RE_1LF0RA_0LE0RG_---0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6002_11 : ~halts (TM_from_str "1RB1LD_1RC0RE_1LA1LB_0RG1LE_0LF0LA_0RG---_1RB0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LE_1RA1RB_0LG1RE_0RF0RA_0LG---_1LB0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6002_12 : ~halts (TM_from_str "1RB1LD_1RC0RF_1LA0RB_1RE1RD_0RF0LA_1LF0RG_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LF_1RA0LB_1LE1LD_0LF0RA_1RF0LG_---0LC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6002_13 : ~halts (TM_from_str "1RB1LD_1RC1RA_0RD0RB_0LE0LF_1LA---_1LG1LF_0RC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LA_0LD0LB_0RE0RF_1RA---_1RG1RF_0LC1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6002_14 : ~halts (TM_from_str "1RB1LD_1RC1RA_1LA0RB_---0RE_0LF1LE_1LG1LF_0RC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LA_1RA0LB_---0LE_0RF1RE_1RG1RF_0LC1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6002_15 : ~halts (TM_from_str "1RB1LD_1RC1RG_1LD---_0RB1LE_0LD0LF_0RF1LA_1RB1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LG_1RD---_0LB1RE_0RD0RF_0LF1RA_1LB1LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6002_16 : ~halts (TM_from_str "1RB1LD_1RC1RG_1RD0LA_1RE0LC_1LF1RB_0RG0LF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LG_1LD0RA_1LE0RC_1RF1LB_0LG0RF_1LA---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6002_17 : ~halts (TM_from_str "1RB1LE_0RC0LF_1LD0RB_1LA0LC_0LC0LG_1RF1RA_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0RF_1RD0LB_1RA0RC_0RC0RG_1LF1LA_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6002_18 : ~halts (TM_from_str "1RB1LE_0RC0LF_1RD0RG_0LE---_0LA1RF_1LB0LE_1LF1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0RF_1LD0LG_0RE---_0RA1LF_1RB0RE_1RF1LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6002_19 : ~halts (TM_from_str "1RB1LE_0RC0RF_1LD---_0RA0RG_0LE1RA_1LF0RD_1LA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LF_1RD---_0LA0LG_0RE1LA_1RF0LD_1RA0LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6002_20 : ~halts (TM_from_str "1RB1LE_0RC1LC_1LD1RD_0LA0RD_1LF1LC_0LG0LD_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1RC_1RD1LD_0RA0LD_1RF1RC_0RG0RD_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6002_21 : ~halts (TM_from_str "1RB1LE_0RC1RC_1LD1LE_0LD1RA_1LG1LF_0RC0RF_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LC_1RD1RE_0RD1LA_1RG1RF_0LC0LF_1RB---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6002_22 : ~halts (TM_from_str "1RB1LE_1LC0LF_0RG1LD_1LE---_1RF0LE_0LB0RA_0RA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0RF_0LG1RD_1RE---_1LF0RE_0RB0LA_0LA0LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6002_23 : ~halts (TM_from_str "1RB1LE_1LC0RA_1LG1LD_1RC1LA_1RF---_1LB0RF_0LB1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LA_1RG1RD_1LC1RA_1LF---_1RB0LF_0RB1RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6002_24 : ~halts (TM_from_str "1RB1LE_1LC1LF_---0RD_0LA1RE_1LB0RG_0LA0LD_0RF1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1RF_---0LD_0RA1LE_1RB0LG_0RA0RD_0LF1LG") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
