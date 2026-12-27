(* CTL7D_5857.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5857) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5857_00 : ~halts (TM_from_str "1RB1LE_1RC1RG_1RD0LC_0RE1RA_0LF0RD_1LF1LC_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LG_1LD0RC_0LE1LA_0RF0LD_1RF1RC_---0RD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5857_01 : ~halts (TM_from_str "1RB1LF_0LC1RD_1LE0RD_0RC1RD_1LA0RA_0LC0LG_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC1LD_1RE0LD_0LC1LD_1RA0LA_0RC0RG_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5857_02 : ~halts (TM_from_str "1RB1LF_0RC0LD_1RD0RC_1LB1RE_1RA0LF_1LG0LA_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0RD_1LD0LC_1RB1LE_1LA0RF_1RG0RA_1RB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5857_03 : ~halts (TM_from_str "1RB1LF_0RC0RG_1RD0RB_0RE---_1LE0RA_0LF1RA_1LG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0LG_1LD0LB_0LE---_1RE0LA_0RF1LA_1RG0LC") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5857_04 : ~halts (TM_from_str "1RB1LF_1LC0RB_1RD0RB_1LE1RC_1LG0LA_1LB0LE_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LB_1LD0LB_1RE1LC_1RG0RA_1RB0RE_0RF---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5857_05 : ~halts (TM_from_str "1RB1LF_1LC0RD_0LA1LD_0RB1RE_1RD0LA_0LG0LC_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LD_0RA1RD_0LB1LE_1LD0RA_0RG0RC_1RE---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5857_06 : ~halts (TM_from_str "1RB1LF_1LC0RE_0RA0LD_1LA0LF_0LC0RA_0LC0RG_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LE_0LA0RD_1RA0RF_0RC0LA_0RC0LG_---1LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5857_07 : ~halts (TM_from_str "1RB1LF_1LC1RA_0RE0LD_0LE0LC_1RA1LF_---1RG_0RA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LA_0LE0RD_0RE0RC_1LA1RF_---1LG_0LA0LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5857_08 : ~halts (TM_from_str "1RB1LF_1LC1RC_1LD0RC_0RE0LA_1LC1LA_1LE0LG_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LC_1RD0LC_0LE0RA_1RC1RA_1RE0RG_---0RD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5857_09 : ~halts (TM_from_str "1RB1LF_1LC1RG_---1LD_0LE0LA_1RF0RF_0RG0LG_0LC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LG_---1RD_0RE0RA_1LF0LF_0LG0RG_0RC1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5857_10 : ~halts (TM_from_str "1RB1LF_1RC0LG_0RD0LA_1RE0RC_1LA0RC_0LG1LE_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0RG_0LD0RA_1LE0LC_1RA0LC_0RG1RE_---1RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5857_11 : ~halts (TM_from_str "1RB1LF_1RC0LG_1RD---_0RE1RA_1LF1LG_0LB0RF_0RF0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0RG_1LD---_0LE1LA_1RF1RG_0RB0LF_0LF0RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5857_12 : ~halts (TM_from_str "1RB1LF_1RC0RE_1LD0RC_0LA1LB_1RC1LA_0LG0LD_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LE_1RD0LC_0RA1RB_1LC1RA_0RG0RD_---1LC") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5857_13 : ~halts (TM_from_str "1RB1LF_1RC1LE_0RD---_1LD0RB_0LE1RA_0RG0RF_1LC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1RE_0LD---_1RD0LB_0RE1LA_0LG0LF_1RC0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5857_14 : ~halts (TM_from_str "1RB1LF_1RC1RG_1LD0LB_1RE0LD_0LA0RB_0RE0LC_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LG_1RD0RB_1LE0RD_0RA0LB_0LE0RC_0LF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5857_15 : ~halts (TM_from_str "1RB1LG_0LC1RA_0LE1LD_0LB0LF_1RF---_0RF1LA_0RG0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC1LA_0RE1RD_0RB0RF_1LF---_0LF1RA_0LG0RD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5857_16 : ~halts (TM_from_str "1RB1LG_0LC1RE_0RC0RD_1LA0LE_0RF0LB_1LD1LC_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC1LE_0LC0LD_1RA0RE_0LF0RB_1RD1RC_---0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5857_17 : ~halts (TM_from_str "1RB1LG_0RC0RG_1RD---_1LE1LD_0RD1LF_0LF1RA_1RC0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0LG_1LD---_1RE1RD_0LD1RF_0RF1LA_1LC0LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5857_18 : ~halts (TM_from_str "1RB1LG_0RC1LE_1RD1RC_1RE1RE_1LF0LA_---1LA_0RC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1RE_1LD1LC_1LE1LE_1RF0RA_---1RA_0LC0RB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5857_19 : ~halts (TM_from_str "1RB1LG_1LC0RA_1LD0LD_1LE1LA_0RD0LF_0LC0RA_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LA_1RD0RD_1RE1RA_0LD0RF_0RC0LA_0LF---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5857_20 : ~halts (TM_from_str "1RB1LG_1LC0RB_1LE1LD_1RB0LA_0LC0LF_1RG0RD_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LB_1RE1RD_1LB0RA_0RC0RF_1LG0LD_1LE---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5857_21 : ~halts (TM_from_str "1RB1LG_1LC0RD_1LA1LC_---1RE_1RA0LF_0RE1LF_0RE1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LD_1RA1RC_---1LE_1LA0RF_0LE1RF_0LE1LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5857_22 : ~halts (TM_from_str "1RB1RA_0RC0LF_0LD---_1RE0LG_1LF0RA_0RA1LD_0RE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0RF_0RD---_1LE0RG_1RF0LA_0LA1RD_0LE0RB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5857_23 : ~halts (TM_from_str "1RB1RA_0RC0LG_1LC1LD_1LE1LG_1LF0RA_1RG---_1RE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0RG_1RC1RD_1RE1RG_1RF0LA_1LG---_1LE0RD") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5857_24 : ~halts (TM_from_str "1RB1RA_0RC1RG_1LD0RB_0LE---_1RF1LF_1LA0LF_1RF1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC1LG_1RD0LB_0RE---_1LF1RF_1RA0RF_1LF1LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
