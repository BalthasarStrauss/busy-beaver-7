(* CTL7D_3529.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3529) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3529_00 : ~halts (TM_from_str "1RB0LB_1LC1RG_1RE0LD_1LC0LC_1RA0RF_1RE0RA_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LG_1LE0RD_1RC0RC_1LA0LF_1LE0LA_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3529_01 : ~halts (TM_from_str "1RB0LB_1RC0LA_0RD1LG_1LE0RF_0LB---_1RG1RE_0LC0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RA_0LD1RG_1RE0LF_0RB---_1LG1LE_0RC0LG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3529_02 : ~halts (TM_from_str "1RB0LB_1RC0LA_1LB1RD_0RE---_1RF0RF_0RG0LF_1RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RA_1RB1LD_0LE---_1LF0LF_0LG0RF_1LA0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3529_03 : ~halts (TM_from_str "1RB0LB_1RC0LA_1RD0RF_1LE0RB_0RD1LB_0RG1RA_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RA_1LD0LF_1RE0LB_0LD1RB_0LG1LA_0RD---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3529_04 : ~halts (TM_from_str "1RB0LB_1RC0LG_1LD0RF_0RC1LE_1LD0RC_1RA1LG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RG_1RD0LF_0LC1RE_1RD0LC_1LA1RG_0RC---") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3529_05 : ~halts (TM_from_str "1RB0LB_1RC0RG_1LD1RD_1RE0LE_1LF0LD_0LC0LA_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0LG_1RD1LD_1LE0RE_1RF0RD_0RC0RA_1LA---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3529_06 : ~halts (TM_from_str "1RB0LB_1RC1LA_1LD0RF_---1LE_1RC0RB_1RB0RG_1RD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1RA_1RD0LF_---1RE_1LC0LB_1LB0LG_1LD0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3529_07 : ~halts (TM_from_str "1RB0LB_1RC1LA_1RD1LG_0RE0RA_1LF0LC_1LC---_1RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1RA_1LD1RG_0LE0LA_1RF0RC_1RC---_1LA0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3529_08 : ~halts (TM_from_str "1RB0LB_1RC1LB_0RD1LA_1RE0RE_1RF0LA_0RG1RD_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1RB_0LD1RA_1LE0LE_1LF0RA_0LG1LD_1RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3529_09 : ~halts (TM_from_str "1RB0LB_1RC1RB_1LD0RF_1RA0LE_1LB0LD_1RA1RG_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1LB_1RD0LF_1LA0RE_1RB0RD_1LA1LG_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3529_10 : ~halts (TM_from_str "1RB0LB_1RC1RB_1LD0RG_1RF0LE_1LB0LD_0LG---_1RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1LB_1RD0LG_1LF0RE_1RB0RD_0RG---_1LA0LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3529_11 : ~halts (TM_from_str "1RB0LB_1RC1RF_1RD0LE_0RE0RA_1LA0LA_1LE0RG_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1LF_1LD0RE_0LE0LA_1RA0RA_1RE0LG_1RF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3529_12 : ~halts (TM_from_str "1RB0LB_1RC1RG_0RD0LC_1LE1LA_0LF---_0RC1LD_1LF0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1LG_0LD0RC_1RE1RA_0RF---_0LC1RD_1RF0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3529_13 : ~halts (TM_from_str "1RB0LC_0LA0RD_1LA1LG_0RE1RF_1LE1LA_---1RE_0RF1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RA0LD_1RA1RG_0LE1LF_1RE1RA_---1LE_0LF1RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3529_14 : ~halts (TM_from_str "1RB0LC_0LA1RE_1RD1LA_0RB1LF_1LD0RG_1LC1RF_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RA1LE_1LD1RA_0LB1RF_1RD0LG_1RC1LF_---0LF") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3529_15 : ~halts (TM_from_str "1RB0LC_0LB0RC_1RD1LE_0LC0RA_1RF0LE_1RD1RG_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RB0LC_1LD1RE_0RC0LA_1LF0RE_1LD1LG_1RE---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3529_16 : ~halts (TM_from_str "1RB0LC_0LC0LB_0RF0LD_1LE---_1LA0RG_1RE0RB_0RE1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC0RB_0LF0RD_1RE---_1RA0LG_1LE0LB_0LE1LF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3529_17 : ~halts (TM_from_str "1RB0LC_0LC0LG_0RE1LD_1LC0LA_---1RF_1LB1RF_1RD1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC0RG_0LE1RD_1RC0RA_---1LF_1RB1LF_1LD1LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3529_18 : ~halts (TM_from_str "1RB0LC_0LC1RD_1LE1LA_0RC0RG_1LE1LF_---0LA_0RB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC1LD_1RE1RA_0LC0LG_1RE1RF_---0RA_0LB1LA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3529_19 : ~halts (TM_from_str "1RB0LC_0RC---_1RD1LC_1LA1RE_1RF0LE_1RG1RC_0RB1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC---_1LD1RC_1RA1LE_1LF0RE_1LG1LC_0LB1LF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3529_20 : ~halts (TM_from_str "1RB0LC_0RC0LG_1RD---_0RE1RB_1LF0LB_0LB0RB_1LF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0RG_1LD---_0LE1LB_1RF0RB_0RB0LB_1RF0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3529_21 : ~halts (TM_from_str "1RB0LC_0RC0RA_1LD0LG_1LE0LG_1RG1LF_1LB---_1LA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LA_1RD0RG_1RE0RG_1LG1RF_1RB---_1RA0LB") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3529_22 : ~halts (TM_from_str "1RB0LC_0RC0RA_1LD0RA_1LE0LC_1LF0LE_1RG0LB_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LA_1RD0LA_1RE0RC_1RF0RE_1LG0RB_---1LF") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3529_23 : ~halts (TM_from_str "1RB0LC_0RC0RE_1LD1LF_1LA0RG_0RE1RA_0LD---_0LD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LE_1RD1RF_1RA0LG_0LE1LA_0RD---_0RD0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3529_24 : ~halts (TM_from_str "1RB0LC_0RC1LF_1RD0LD_0RE1LA_1LF0LB_1LG---_0LC0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1RF_1LD0RD_0LE1RA_1RF0RB_1RG---_0RC0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
