(* CTL7D_2055.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2055) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2055_00 : ~halts (TM_from_str "1RB0LF_0LC0RG_1LE1RD_0RC0RE_1LA0LA_1RC0LA_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0LG_1RE1LD_0LC0LE_1RA0RA_1LC0RA_---0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2055_01 : ~halts (TM_from_str "1RB0LF_0LC0RG_1LE1RD_1RE0LD_1LA0RA_0RB0LC_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0LG_1RE1LD_1LE0RD_1RA0LA_0LB0RC_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2055_02 : ~halts (TM_from_str "1RB0LF_0LC1LF_1RE1RD_0RC---_1LF0RG_1RD0LG_1RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC1RF_1LE1LD_0LC---_1RF0LG_1LD0RG_1LA0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2055_03 : ~halts (TM_from_str "1RB0LF_0LC1RC_0RG1RD_0RE1RB_1RF1RD_1LA1LF_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC1LC_0LG1LD_0LE1LB_1LF1LD_1RA1RF_---0RB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2055_04 : ~halts (TM_from_str "1RB0LF_0LC1RD_1RD1LA_0RE1RG_1LB0RA_1LB0LE_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC1LD_1LD1RA_0LE1LG_1RB0LA_1RB0RE_0RC---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2055_05 : ~halts (TM_from_str "1RB0LF_0LC1RE_1LE1RD_1RC0RA_0LF1LE_0RD0LG_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC1LE_1RE1LD_1LC0LA_0RF1RE_0LD0RG_---0RD") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2055_06 : ~halts (TM_from_str "1RB0LF_0RC0LC_1LD0LA_1LE0RB_1RA1LB_---1RG_1LF1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0RC_1RD0RA_1RE0LB_1LA1RB_---1LG_1RF1LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2055_07 : ~halts (TM_from_str "1RB0LF_0RC0RA_0LD0RG_0LE---_1LF1LE_1LA0LE_1RF0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LA_0RD0LG_0RE---_1RF1RE_1RA0RE_1LF0LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2055_08 : ~halts (TM_from_str "1RB0LF_0RC0RC_1RD1LA_1LE0RC_1LA1LE_1LE0LG_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LC_1LD1RA_1RE0LC_1RA1RE_1RE0RG_---1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2055_09 : ~halts (TM_from_str "1RB0LF_0RC0RD_1LA1RC_1LE0RE_0LF0RG_1RA0LA_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LD_1RA1LC_1RE0LE_0RF0LG_1LA0RA_0RE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2055_10 : ~halts (TM_from_str "1RB0LF_0RC0RD_1LA1RE_1LE0RE_0LF0RG_1RA0LA_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LD_1RA1LE_1RE0LE_0RF0LG_1LA0RA_0RE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2055_11 : ~halts (TM_from_str "1RB0LF_0RC1LA_1RD0LA_1LE0RB_1RB0LD_1LG1LG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1RA_1LD0RA_1RE0LB_1LB0RD_1RG1RG_0RE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2055_12 : ~halts (TM_from_str "1RB0LF_0RC1LB_1LD1LF_0RE0LG_1LA1RD_1RD0LD_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1RB_1RD1RF_0LE0RG_1RA1LD_1LD0RD_---1LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2055_13 : ~halts (TM_from_str "1RB0LF_0RC1LB_1RD0RA_0RE1RE_1LA1LF_1RC1LG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1RB_1LD0LA_0LE1LE_1RA1RF_1LC1RG_---0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2055_14 : ~halts (TM_from_str "1RB0LF_0RC1RC_0RD1RA_1RE0RF_1LA0RA_1LE0RG_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LC_0LD1LA_1LE0LF_1RA0LA_1RE0LG_1RD---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2055_15 : ~halts (TM_from_str "1RB0LF_0RC1RD_1LD1RG_0RE1RG_---1RF_1LA1LF_0RC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LD_1RD1LG_0LE1LG_---1LF_1RA1RF_0LC1LB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2055_16 : ~halts (TM_from_str "1RB0LF_0RC1RE_1LD0LA_1LE0LG_0RA0LD_0RB---_0LC1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LE_1RD0RA_1RE0RG_0LA0RD_0LB---_0RC1LE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2055_17 : ~halts (TM_from_str "1RB0LF_0RC1RF_1LC1RD_1RA0LE_1RB0LD_0RE1RG_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LF_1RC1LD_1LA0RE_1LB0RD_0LE1LG_1LE---") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2055_18 : ~halts (TM_from_str "1RB0LF_0RC1RG_1LD1LF_1LE1LD_0RA1RA_1RE0LC_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LG_1RD1RF_1RE1RD_0LA1LA_1LE0RC_0RA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2055_19 : ~halts (TM_from_str "1RB0LF_1LC---_1RD1RD_1RG1RE_1LF0RC_1RD0LA_0LG1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC---_1LD1LD_1LG1LE_1RF0LC_1LD0RA_0RG1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2055_20 : ~halts (TM_from_str "1RB0LF_1LC0LE_1RA0RD_1RC1LA_1RG1LD_1LE0LB_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0RE_1LA0LD_1LC1RA_1LG1RD_1RE0RB_0LE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2055_21 : ~halts (TM_from_str "1RB0LF_1LC0RB_0RE0LD_0LC1LD_1RA0LF_0RA1LG_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LB_0LE0RD_0RC1RD_1LA0RF_0LA1RG_1RA---") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2055_22 : ~halts (TM_from_str "1RB0LF_1LC0RC_1RD1LA_1RE1RB_1RA---_0LD1RG_0LG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LC_1LD1RA_1LE1LB_1LA---_0RD1LG_0RG0RA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2055_23 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LE1LA_0RB1LA_1LA---_1LG0LD_1LC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LD_1RE1RA_0LB1RA_1RA---_1RG0RD_1RC1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2055_24 : ~halts (TM_from_str "1RB0LF_1LC0RD_1RD0LC_1RE0RG_1LE0RF_1RA0LB_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LD_1LD0RC_1LE0LG_1RE0LF_1LA0RB_1LF---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
