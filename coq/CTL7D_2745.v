(* CTL7D_2745.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2745) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2745_00 : ~halts (TM_from_str "1RB0LG_1LC0RA_1RE0LD_0LC1LB_1RB0RF_0RA1RA_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LA_1LE0RD_0RC1RB_1LB0LF_0LA1LA_0LC---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2745_01 : ~halts (TM_from_str "1RB0LG_1LC0RE_0LA1LD_1RE1LC_1RA1LF_1RE0LF_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LE_0RA1RD_1LE1RC_1LA1RF_1LE0RF_---0LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2745_02 : ~halts (TM_from_str "1RB0LG_1LC0RF_0LD0LB_1RE1LA_0RF1RA_1LB0RD_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LF_0RD0RB_1LE1RA_0LF1LA_1RB0LD_---0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2745_03 : ~halts (TM_from_str "1RB0LG_1LC1RC_1RA0RD_1RF1LE_1LD0RG_0LG0RC_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LC_1LA0LD_1LF1RE_1RD0LG_0RG0LC_---0RE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2745_04 : ~halts (TM_from_str "1RB0LG_1LC1RF_0LD0LC_0RE1RB_1RE1LB_1LA0RB_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LF_0RD0RC_0LE1LB_1LE1RB_1RA0LB_1RF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2745_05 : ~halts (TM_from_str "1RB0LG_1RC1LD_0LB---_1LE0LB_1RF0LD_1RA1RG_0RE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1RD_0RB---_1RE0RB_1LF0RD_1LA1LG_0LE1LG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2745_06 : ~halts (TM_from_str "1RB0LG_1RC1RD_0RD0LB_1LE0RA_0LF0LE_0RA1LA_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LD_0LD0RB_1RE0LA_0RF0RE_0LA1RA_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2745_07 : ~halts (TM_from_str "1RB0LG_1RC1RF_1LD0RF_1LA0LE_1LC1LD_1RA1RB_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LF_1RD0LF_1RA0RE_1RC1RD_1LA1LB_---0LE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2745_08 : ~halts (TM_from_str "1RB0RA_0LC0LB_0RG0LD_1RE0RE_1LE1LF_0LC---_1LC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0RB_0LG0RD_1LE0LE_1RE1RF_0RC---_1RC1LA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2745_09 : ~halts (TM_from_str "1RB0RA_0LC0LF_1LC0LD_1RE1LD_1RA0RF_0RG0RB_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0RF_1RC0RD_1LE1RD_1LA0LF_0LG0LB_---0LA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2745_10 : ~halts (TM_from_str "1RB0RA_0LC0LG_1LD0LC_1RE---_1RA1RF_1LF1LB_1RE1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0RG_1RD0RC_1LE---_1LA1LF_1RF1RB_1LE1RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2745_11 : ~halts (TM_from_str "1RB0RA_0LC0RE_0LD1RD_1LE1LF_1RA0LD_1LC0LG_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0LE_0RD1LD_1RE1RF_1LA0RD_1RC0RG_0LB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2745_12 : ~halts (TM_from_str "1RB0RA_0LC0RE_0LE1RD_1LD0LB_1RA0LF_0LD0LG_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0LE_0RE1LD_1RD0RB_1LA0RF_0RD0RG_1RF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2745_13 : ~halts (TM_from_str "1RB0RA_0LC0RE_0LF1LD_0LE0LA_1RA0LC_---1LG_1RD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0LE_0RF1RD_0RE0RA_1LA0RC_---1RG_1LD0LA") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2745_14 : ~halts (TM_from_str "1RB0RA_0RC---_1LD0RF_0LE0RA_1LG1LF_1LE1RC_0RC1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC---_1RD0LF_0RE0LA_1RG1RF_1RE1LC_0LC1RD") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2745_15 : ~halts (TM_from_str "1RB0RA_0RC0LF_1RD1LF_1LE0RG_0LF0LE_1RA1LE_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC0RF_1LD1RF_1RE0LG_0RF0RE_1LA1RE_0LA---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2745_16 : ~halts (TM_from_str "1RB0RA_0RC1RG_1LD0LE_0LE---_1LF1LC_1LA1RE_1RB0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC1LG_1RD0RE_0RE---_1RF1RC_1RA1LE_1LB0LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2745_17 : ~halts (TM_from_str "1RB0RA_1LC0RC_1RA0LD_1LC1LE_1LF0LF_0LD1RG_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0LC_1LA0RD_1RC1RE_1RF0RF_0RD1LG_---1RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2745_18 : ~halts (TM_from_str "1RB0RA_1LC1LD_0LA0LD_1RE0LE_0RF0LG_1LC1RE_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1RD_0RA0RD_1LE0RE_0LF0RG_1RC1LE_---1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2745_19 : ~halts (TM_from_str "1RB0RA_1LC1RG_1RF0RD_1RC0LE_1LD0LD_1RA1RD_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LG_1LF0LD_1LC0RE_1RD0RD_1LA1LD_1LE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2745_20 : ~halts (TM_from_str "1RB0RA_1RC0LA_0LD0RA_---1LE_1RC0LF_0LB0LG_0LB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC0RA_0RD0LA_---1RE_1LC0RF_0RB0RG_0RB0RC") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2745_21 : ~halts (TM_from_str "1RB0RA_1RC1LD_1LB1RF_---1LE_1LC0LA_0LE1RG_1RC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC1RD_1RB1LF_---1RE_1RC0RA_0RE1LG_1LC0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2745_22 : ~halts (TM_from_str "1RB0RA_1RC1LF_1RD0LE_1LE0RE_1LG1RB_1LA0LD_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC1RF_1LD0RE_1RE0LE_1RG1LB_1RA0RD_1RB---") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2745_23 : ~halts (TM_from_str "1RB0RA_1RC1RF_0RD1RD_1LE0LA_1LC0LG_0LE---_1RC1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC1LF_0LD1LD_1RE0RA_1RC0RG_0RE---_1LC1RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2745_24 : ~halts (TM_from_str "1RB0RB_0LC1RD_1RD1LC_1RG1LE_---0LF_1RD0LD_1LC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0RC1LD_1LD1RC_1LG1RE_---0RF_1LD0RD_1RC1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
