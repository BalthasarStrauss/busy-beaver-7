(* CTL7D_055.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 55) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_055_00 : ~halts (TM_from_str "1RB0LE_1LC0LG_---1LD_1RE0RF_0LA1RA_1LA1RD_1LE1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0RG_---1RD_1LE0LF_0RA1LA_1RA1LD_1RE1RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_055_01 : ~halts (TM_from_str "1RB0LE_1LC0RA_1RA0LD_0LE0LA_0RC1LF_0LF1LG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LA_1LA0RD_0RE0RA_0LC1RF_0RF1RG_0RC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_055_02 : ~halts (TM_from_str "1RB0LE_1LC0RA_1RA0LD_0LE0LA_0RC1LF_1LF1LG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LA_1LA0RD_0RE0RA_0LC1RF_1RF1RG_0RC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_055_03 : ~halts (TM_from_str "1RB0LE_1LC0RA_1RF0LD_1LA0LB_0LC1RF_1RC1RG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LA_1LF0RD_1RA0RB_0RC1LF_1LC1LG_0LE---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_055_04 : ~halts (TM_from_str "1RB0LE_1LC0RC_1RA0LD_1RC0LF_0RB1LA_1LG---_0LB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LC_1LA0RD_1LC0RF_0LB1RA_1RG---_0RB1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_055_05 : ~halts (TM_from_str "1RB0LE_1LC0RC_1RA0LD_1RC0LF_1LA1LA_1LG---_0LB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LC_1LA0RD_1LC0RF_1RA1RA_1RG---_0RB1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_055_06 : ~halts (TM_from_str "1RB0LE_1LC0RC_1RA0LD_1RC0LF_1RE1LA_1LG---_0LB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LC_1LA0RD_1LC0RF_1LE1RA_1RG---_0RB1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_055_07 : ~halts (TM_from_str "1RB0LE_1LC0RD_---1LA_1RE1RD_1LC0RF_0LD1LG_0LF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LD_---1RA_1LE1LD_1RC0LF_0RD1RG_0RF1RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_055_08 : ~halts (TM_from_str "1RB0LE_1LC0RF_0LA0LD_1LE0LF_0RB0RG_1RB1RE_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LF_0RA0RD_1RE0RF_0LB0LG_1LB1LE_---0RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_055_09 : ~halts (TM_from_str "1RB0LE_1LC0RF_1RD1LC_1RG0RA_1LA0LC_0RC---_1RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LF_1LD1RC_1LG0LA_1RA0RC_0LC---_1LA1LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_055_10 : ~halts (TM_from_str "1RB0LE_1LC0RG_1LB0RD_0RB1RE_1LF0RD_0LA0LE_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LG_1RB0LD_0LB1LE_1RF0LD_0RA0RE_1RF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_055_11 : ~halts (TM_from_str "1RB0LE_1LC1LB_1LA0RD_0RG1RC_1LF---_0LA0LE_1LA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1RB_1RA0LD_0LG1LC_1RF---_0RA0RE_1RA0LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_055_12 : ~halts (TM_from_str "1RB0LE_1LC1LE_0RD0LB_1RA1RC_1LF1RF_0RC0LG_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1RE_0LD0RB_1LA1LC_1RF1LF_0LC0RG_1RA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_055_13 : ~halts (TM_from_str "1RB0LE_1LC1LE_1LD0LB_1LE1RC_0RA0RF_0RG1RE_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1RE_1RD0RB_1RE1LC_0LA0LF_0LG1LE_---0RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_055_14 : ~halts (TM_from_str "1RB0LE_1LC1LE_1LD0LB_1LE1RC_0RA0RF_0RG1RE_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1RE_1RD0RB_1RE1LC_0LA0LF_0LG1LE_---1LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_055_15 : ~halts (TM_from_str "1RB0LE_1LC1LE_1RA1RD_0RF1LA_1LA0LD_1RC0RG_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1RE_1LA1LD_0LF1RA_1RA0RD_1LC0LG_1LF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_055_16 : ~halts (TM_from_str "1RB0LE_1LC1LF_1LA0RD_0RG1RC_1LA---_1LB0LA_1LF0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1RF_1RA0LD_0LG1LC_1RA---_1RB0RA_1RF0LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_055_17 : ~halts (TM_from_str "1RB0LE_1LC1LF_1LC0RD_---1RE_1LA0RF_1RG0LA_0LG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1RF_1RC0LD_---1LE_1RA0LF_1LG0RA_0RG0LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_055_18 : ~halts (TM_from_str "1RB0LE_1LC1RA_---1LD_1LA1LF_0LB1LD_1LG1RF_0RF0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LA_---1RD_1RA1RF_0RB1RD_1RG1LF_0LF0LB") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_055_19 : ~halts (TM_from_str "1RB0LE_1LC1RA_0LD0LC_1RE0LA_1RE1RF_0RG---_1RA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LA_0RD0RC_1LE0RA_1LE1LF_0LG---_1LA0LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_055_20 : ~halts (TM_from_str "1RB0LE_1LC1RB_---0RD_1LE1RD_1LG1LF_1RD1LA_1LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LB_---0LD_1RE1LD_1RG1RF_1LD1RA_1RA0RC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_055_21 : ~halts (TM_from_str "1RB0LE_1LC1RB_---0RD_1LE1RD_1LG1LF_1RD1LA_1RE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LB_---0LD_1RE1LD_1RG1RF_1LD1RA_1LE0RC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_055_22 : ~halts (TM_from_str "1RB0LE_1LC1RC_1LA1LD_0RA1RG_1LF---_1LC1LF_1LB0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LC_1RA1RD_0LA1LG_1RF---_1RC1RF_1RB0LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_055_23 : ~halts (TM_from_str "1RB0LE_1LC1RC_1RF1LD_0LE1RE_1LA0LD_0RG0RA_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LC_1LF1RD_0RE1LE_1RA0RD_0LG0LA_0LB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_055_24 : ~halts (TM_from_str "1RB0LE_1LC1RD_---1LA_0RG1RB_1RA0LF_1LA1LF_1LB0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LD_---1RA_0LG1LB_1LA0RF_1RA1RF_1RB0LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
