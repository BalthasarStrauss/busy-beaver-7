(* CTL7D_2032.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2032) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2032_00 : ~halts (TM_from_str "1RB1RG_1LC0RA_1LA1RD_1LC1LE_1LD0LF_1LG---_0RD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LA_1RA1LD_1RC1RE_1RD0RF_1RG---_0LD0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2032_01 : ~halts (TM_from_str "1RB1RG_1LC0RA_1LD0LB_1RE0LC_1LF0RD_1LD1RF_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LA_1RD0RB_1LE0RC_1RF0LD_1RD1LF_---1LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2032_02 : ~halts (TM_from_str "1RB1RG_1LC0RA_1LD0LB_1RE0LC_1RF0RD_1LD0LG_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LA_1RD0RB_1LE0RC_1LF0LD_1RD0RG_---1LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2032_03 : ~halts (TM_from_str "1RB1RG_1LC0RA_1LD0LC_0LE0RC_1LF0LF_0RB---_0RB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LA_1RD0RC_0RE0LC_1RF0RF_0LB---_0LB0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2032_04 : ~halts (TM_from_str "1RB1RG_1LC0RA_1LD0LC_0LE0RC_1LF0LG_0RB---_0RB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LA_1RD0RC_0RE0LC_1RF0RG_0LB---_0LB0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2032_05 : ~halts (TM_from_str "1RB1RG_1LC0RA_1LD0LC_0LE0RC_1LF1LC_0RB---_0RB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LA_1RD0RC_0RE0LC_1RF1RC_0LB---_0LB0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2032_06 : ~halts (TM_from_str "1RB1RG_1LC0RA_1LD0LC_0LE0RC_1LF1LC_0RB---_0RB1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LA_1RD0RC_0RE0LC_1RF1RC_0LB---_0LB1LE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2032_07 : ~halts (TM_from_str "1RB1RG_1LC0RA_1LD0LC_0LE0RF_0RA1LD_0RD0LB_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LA_1RD0RC_0RE0LF_0LA1RD_0LD0RB_0LF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2032_08 : ~halts (TM_from_str "1RB1RG_1LC0RA_1LD0LC_0LE0RG_1LF0LF_0RB---_0RB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LA_1RD0RC_0RE0LG_1RF0RF_0LB---_0LB0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2032_09 : ~halts (TM_from_str "1RB1RG_1LC0RA_1LD0LC_0LE0RG_1LF0LG_0RB---_0RB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LA_1RD0RC_0RE0LG_1RF0RG_0LB---_0LB0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2032_10 : ~halts (TM_from_str "1RB1RG_1LC0RA_1LD0LC_0LE0RG_1LF1LC_0RB---_0RB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LA_1RD0RC_0RE0LG_1RF1RC_0LB---_0LB0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2032_11 : ~halts (TM_from_str "1RB1RG_1LC0RA_1LD0LC_1LE0RF_1RF0RC_0RD0LB_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LA_1RD0RC_1RE0LF_1LF0LC_0LD0RB_0LF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2032_12 : ~halts (TM_from_str "1RB1RG_1LC0RA_1LD0LC_1RE0LF_1RB0RD_1RF1LC_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LA_1RD0RC_1LE0RF_1LB0LD_1LF1RC_0RE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2032_13 : ~halts (TM_from_str "1RB1RG_1LC0RA_1LD1LB_0LE0LF_1RF1LB_0LB---_1RB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LA_1RD1RB_0RE0RF_1LF1RB_0RB---_1LB0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2032_14 : ~halts (TM_from_str "1RB1RG_1LC0RA_1LD1RC_0RB0LE_1LC0LF_0LE0RB_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LA_1RD1LC_0LB0RE_1RC0RF_0RE0LB_0LB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2032_15 : ~halts (TM_from_str "1RB1RG_1LC0RA_1LD1RC_0RB0LE_1LC0LF_0LE0RE_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LA_1RD1LC_0LB0RE_1RC0RF_0RE0LE_0LB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2032_16 : ~halts (TM_from_str "1RB1RG_1LC0RA_1LE0LD_0LB0LC_0RE1RF_1RF1RB_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LA_1RE0RD_0RB0RC_0LE1LF_1LF1LB_---0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2032_17 : ~halts (TM_from_str "1RB1RG_1LC0RA_1LE0LD_0LC0LC_1RE0RF_0RA1LD_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LA_1RE0RD_0RC0RC_1LE0LF_0LA1RD_1LE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2032_18 : ~halts (TM_from_str "1RB1RG_1LC0RA_1LE0LD_1LB0LG_1RF---_1LD0RA_0RF1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LA_1RE0RD_1RB0RG_1LF---_1RD0LA_0LF1LB") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2032_19 : ~halts (TM_from_str "1RB1RG_1LC0RA_1LE0LD_1LB1LD_1RF---_1LD0RA_0RF1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LA_1RE0RD_1RB1RD_1LF---_1RD0LA_0LF1LB") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2032_20 : ~halts (TM_from_str "1RB1RG_1LC0RA_1LE0LD_1LB1LD_1RF---_1LF0RA_0RF1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LA_1RE0RD_1RB1RD_1LF---_1RF0LA_0LF1LB") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2032_21 : ~halts (TM_from_str "1RB1RG_1LC0RA_1LE0RD_0LA1RC_1LF0LF_0RB0LE_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LA_1RE0LD_0RA1LC_1RF0RF_0LB0RE_---1LB") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2032_22 : ~halts (TM_from_str "1RB1RG_1LC0RA_1LE0RD_1RC1RC_1LF0LF_0RB0LE_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LA_1RE0LD_1LC1LC_1RF0RF_0LB0RE_---1LB") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2032_23 : ~halts (TM_from_str "1RB1RG_1LC0RA_1LE1LD_1LC1LC_0LF0LC_1LA---_0RC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LA_1RE1RD_1RC1RC_0RF0RC_1RA---_0LC1LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2032_24 : ~halts (TM_from_str "1RB1RG_1LC0RA_1LE1LD_1RC1LC_0LF0LC_1LA---_0RC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LA_1RE1RD_1LC1RC_0RF0RC_1RA---_0LC1LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
