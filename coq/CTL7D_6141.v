(* CTL7D_6141.v — 21 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6141) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6141_00 : ~halts (TM_from_str "1RB1RC_1LA0LB_1LB0RD_1RE0RG_0RF1LC_0RC---_1LG0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA0RB_1RB0LD_1LE0LG_0LF1RC_0LC---_1RG0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6141_01 : ~halts (TM_from_str "1RB1RC_1LB1LC_1LD0RA_1RE1LF_1RA0LC_0LE0LG_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RB1RC_1RD0LA_1LE1RF_1LA0RC_0RE0RG_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6141_02 : ~halts (TM_from_str "1RB1RC_1LC---_1LF0LD_1LE0RG_0RA1LD_1RA1RF_1RD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC---_1RF0RD_1RE0LG_0LA1RD_1LA1LF_1LD0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6141_03 : ~halts (TM_from_str "1RB1RC_1LC0RG_1LD0RA_0LE0LB_0RF0LF_0RG---_1RG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LG_1RD0LA_0RE0RB_0LF0RF_0LG---_1LG1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6141_04 : ~halts (TM_from_str "1RB1RD_0LB1LC_0LD0RA_0RA1LE_1LF0LG_1RC1RB_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0RB1RC_0RD0LA_0LA1RE_1RF0RG_1LC1LB_0RC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6141_05 : ~halts (TM_from_str "1RB1RD_0LB1LC_0LD0RA_0RA1LE_1LF0LG_1RF0RA_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0RB1RC_0RD0LA_0LA1RE_1RF0RG_1LF0LA_0RC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6141_06 : ~halts (TM_from_str "1RB1RD_1LC0RD_0LC1RA_0RE0RF_0LF---_1LF0RG_1RD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LD_0RC1LA_0LE0LF_0RF---_1RF0LG_1LD0LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6141_07 : ~halts (TM_from_str "1RB1RD_1LC1LE_0LC1RA_1LE---_0RF0RE_1RG0LG_1LG0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RE_0RC1LA_1RE---_0LF0LE_1LG0RG_1RG0RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6141_08 : ~halts (TM_from_str "1RB1RD_1LC1LG_1LB1RA_0RE0RD_1LF1LC_0LF1RB_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RG_1RB1LA_0LE0LD_1RF1RC_0RF1LB_---1RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6141_09 : ~halts (TM_from_str "1RB1RD_1RC0LC_1LC1LA_1RE0LA_1RG1LF_0RB0RF_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RC_1RC1RA_1LE0RA_1LG1RF_0LB0LF_0LC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6141_10 : ~halts (TM_from_str "1RB1RE_0LC---_0LG1LD_0RA1LF_0RF1RA_1LG0LC_1LD0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC---_0RG1RD_0LA1RF_0LF1LA_1RG0RC_1RD0LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6141_11 : ~halts (TM_from_str "1RB1RE_0RC1LA_1LD1RA_0RB0LF_0RG1RC_1LA0LD_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC1RA_1RD1LA_0LB0RF_0LG1LC_1RA0RD_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6141_12 : ~halts (TM_from_str "1RB1RE_1LB0RC_0LG1LD_1LE---_1LF0RA_1RG1LC_1RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RB0LC_0RG1RD_1RE---_1RF0LA_1LG1RC_1LA0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6141_13 : ~halts (TM_from_str "1RB1RE_1RC0LC_1LC1LD_1RB1RA_0RG1LF_0LE0RF_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0RC_1RC1RD_1LB1LA_0LG1RF_0RE0LF_0LB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6141_14 : ~halts (TM_from_str "1RB1RF_1LC0RF_1LE1LD_1LE---_1RF1LF_0LG0RA_1LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LF_1RE1RD_1RE---_1LF1RF_0RG0LA_1RA0RC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6141_15 : ~halts (TM_from_str "1RB1RF_1LC1RC_1RD1RB_1LE1LD_0RF0LE_1RA0RG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LC_1LD1LB_1RE1RD_0LF0RE_1LA0LG_---0RE") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6141_16 : ~halts (TM_from_str "1RB1RF_1LC1RG_1RE0LD_0LB0RC_0RA0LA_0RG---_0LC1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LG_1LE0RD_0RB0LC_0LA0RA_0LG---_0RC1LD") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6141_17 : ~halts (TM_from_str "1RB1RF_1RC0RB_0RD0LF_0RE---_1LF0LA_0LG1LE_1RE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0LB_0LD0RF_0LE---_1RF0RA_0RG1RE_1LE1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6141_18 : ~halts (TM_from_str "1RB1RG_1LB1LC_1RC1LD_1RF0LE_0RF1LB_1RA1RD_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RB1RC_1LC1RD_1LF0RE_0LF1RB_1LA1LD_---0LF") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6141_19 : ~halts (TM_from_str "1RB1RG_1LC0RE_0LB0LD_1RD1RA_1LF1RG_1LE---_1LB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LE_0RB0RD_1LD1LA_1RF1LG_1RE---_1RB0LG") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6141_20 : ~halts (TM_from_str "1RB1RG_1RC1RA_1RD0LA_1RE0LD_1LE0LF_0RG1LD_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1LA_1LD0RA_1LE0RD_1RE0RF_0LG1RD_0LB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
