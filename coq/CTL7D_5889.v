(* CTL7D_5889.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5889) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5889_00 : ~halts (TM_from_str "1RB0LG_0RC0LA_1RD1RC_1RE0LF_1LF---_1LC1LB_0RD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0RA_1LD1LC_1LE0RF_1RF---_1RC1RB_0LD0RF") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5889_01 : ~halts (TM_from_str "1RB0LG_0RC0LF_0RD0LA_1LD1RE_0RA1LB_0LA0LE_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0RF_0LD0RA_1RD1LE_0LA1RB_0RA0RE_0RA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5889_02 : ~halts (TM_from_str "1RB0LG_0RC0LF_1RD1LE_1LE1LF_0RB1LA_1RA1LD_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0RF_1LD1RE_1RE1RF_0LB1RA_1LA1RD_---0LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5889_03 : ~halts (TM_from_str "1RB0LG_0RC0RA_0LD1RC_0RE0LF_1LF0RB_1LD1LE_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LA_0RD1LC_0LE0RF_1RF0LB_1RD1RE_1RA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5889_04 : ~halts (TM_from_str "1RB0LG_0RC0RA_1LD1RA_1LE---_0LF0LB_0RB1LA_1LG0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LA_1RD1LA_1RE---_0RF0RB_0LB1RA_1RG0RD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5889_05 : ~halts (TM_from_str "1RB0LG_0RC0RD_1LA1RC_1RE---_1LF1LC_0RF0LA_0LF1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LD_1RA1LC_1LE---_1RF1RC_0LF0RA_0RF1LE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5889_06 : ~halts (TM_from_str "1RB0LG_0RC1RA_1LD0LF_1LE0RG_0RF0LE_0LC0RB_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LA_1RD0RF_1RE0LG_0LF0RE_0RC0LB_---1RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5889_07 : ~halts (TM_from_str "1RB0LG_0RC1RA_1LD1LC_0LE0RG_1LF0LC_1RG---_0RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LA_1RD1RC_0RE0LG_1RF0RC_1LG---_0LA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5889_08 : ~halts (TM_from_str "1RB0LG_0RC1RA_1RD0LF_1RE0RG_1LC---_1LC1LF_0RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LA_1LD0RF_1LE0LG_1RC---_1RC1RF_0LA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5889_09 : ~halts (TM_from_str "1RB0LG_0RC1RB_1LD---_1LE0LE_0RG1LF_1LA0LD_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LB_1RD---_1RE0RE_0LG1RF_1RA0RD_0LA1LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5889_10 : ~halts (TM_from_str "1RB0LG_0RC1RB_1LD0LF_1LE---_0RA1LF_0RB1LA_1RD1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LB_1RD0RF_1RE---_0LA1RF_0LB1RA_1LD1RC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5889_11 : ~halts (TM_from_str "1RB0LG_1LC---_0LD0LB_1LE0LG_1RF0RE_1LA1RD_1LB1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC---_0RD0RB_1RE0RG_1LF0LE_1RA1LD_1RB1LD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5889_12 : ~halts (TM_from_str "1RB0LG_1LC0RA_1LD0RD_0RD0RE_1LF1RF_0LB0LF_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LA_1RD0LD_0LD0LE_1RF1LF_0RB0RF_1RA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5889_13 : ~halts (TM_from_str "1RB0LG_1LC0RB_0LD1LA_0RA1LE_0LF0RE_1RA0LC_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LB_0RD1RA_0LA1RE_0RF0LE_1LA0RC_1RE---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5889_14 : ~halts (TM_from_str "1RB0LG_1LC0RB_1LD1LA_0LC0LE_1RF0RA_0RG0LE_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LB_1RD1RA_0RC0RE_1LF0LA_0LG0RE_---1RE") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5889_15 : ~halts (TM_from_str "1RB0LG_1LC0RB_1LD1LA_0LC1LE_1RE0RF_0LD1RB_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LB_1RD1RA_0RC1RE_1LE0LF_0RD1LB_---1LF") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5889_16 : ~halts (TM_from_str "1RB0LG_1LC0RC_1RD1RC_1RE0LF_1LF---_0RC1LA_0RE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LC_1LD1LC_1LE0RF_1RF---_0LC1RA_0LE0RD") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5889_17 : ~halts (TM_from_str "1RB0LG_1LC0RD_---1LA_1LF1RE_1LF0RA_0RE0LD_1RA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LD_---1RA_1RF1LE_1RF0LA_0LE0RD_1LA1RB") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5889_18 : ~halts (TM_from_str "1RB0LG_1LC0RE_0LC0LD_0RD1LA_1LF1RA_0RE---_0LE1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LE_0RC0RD_0LD1RA_1RF1LA_0LE---_0RE1RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5889_19 : ~halts (TM_from_str "1RB0LG_1LC0RE_1LD0LC_0RB0LF_1RB0RE_1LA---_0LC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LE_1RD0RC_0LB0RF_1LB0LE_1RA---_0RC0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5889_20 : ~halts (TM_from_str "1RB0LG_1LC0RF_1LD0LB_1RE1LE_---1LF_0RB1LA_1LF0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LF_1RD0RB_1LE1RE_---1RF_0LB1RA_1RF0RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5889_21 : ~halts (TM_from_str "1RB0LG_1LC1LD_1LA1LB_---0RE_1RC1RF_1LG1RE_1LC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1RD_1RA1RB_---0LE_1LC1LF_1RG1LE_1RC1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5889_22 : ~halts (TM_from_str "1RB0LG_1LC1LG_0RD0LB_1RF0RE_1LF---_0RG1RD_1RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1RG_0LD0RB_1LF0LE_1RF---_0LG1LD_1LA0RC") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5889_23 : ~halts (TM_from_str "1RB0LG_1LC1RA_0LD0LC_1RD0LE_0RE1RF_1LF0RB_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LA_0RD0RC_1LD0RE_0LE1LF_1RF0LB_---1RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5889_24 : ~halts (TM_from_str "1RB0LG_1RC---_1RD0LF_1RE0RC_1LC0RF_0LC1LG_0RA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC---_1LD0RF_1LE0LC_1RC0LF_0RC1RG_0LA1RD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
