(* CTL7D_4431.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4431) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4431_00 : ~halts (TM_from_str "1RB---_0LC0LD_1RE1LA_1LB0LD_0RE0RF_1LG0LB_0LG1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0RD_1LE1RA_1RB0RD_0LE0LF_1RG0RB_0RG1RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4431_01 : ~halts (TM_from_str "1RB---_0LC0RD_1LA1LB_0RD0RE_1LF0LC_0LF1LG_1LC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LD_1RA1RB_0LD0LE_1RF0RC_0RF1RG_1RC0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4431_02 : ~halts (TM_from_str "1RB---_0LC0RE_1LD0LC_1LA---_0RE0RF_1LG0LD_0LG1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LE_1RD0RC_1RA---_0LE0LF_1RG0RD_0RG1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4431_03 : ~halts (TM_from_str "1RB---_0LC1RE_0RF0LD_1LA0LD_1LF0RB_0RB0LG_0LG1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1LE_0LF0RD_1RA0RD_1RF0LB_0LB0RG_0RG1RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4431_04 : ~halts (TM_from_str "1RB---_0RC0RB_0RD0RG_1LD0LE_1LF1LE_0LA1RE_1LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LB_0LD0LG_1RD0RE_1RF1RE_0RA1LE_1RA0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4431_05 : ~halts (TM_from_str "1RB---_0RC0RB_1LD0LF_1RD1RE_0LF1LB_1LF0LG_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LB_1RD0RF_1LD1LE_0RF1RB_1RF0RG_0RA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4431_06 : ~halts (TM_from_str "1RB---_1LC0LE_1LD0LC_0LE0LG_1RA0RF_1RF1RA_0LD1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RE_1RD0RC_0RE0RG_1LA0LF_1LF1LA_0RD1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4431_07 : ~halts (TM_from_str "1RB---_1LC0RC_1RE0LD_1RA1LF_1LD1LB_0LG1LD_1RG1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LC_1LE0RD_1LA1RF_1RD1RB_0RG1RD_1LG1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4431_08 : ~halts (TM_from_str "1RB---_1LC1RD_0LE1RB_0RB0RF_0LG1LB_1LF0RG_1RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LD_0RE1LB_0LB0LF_0RG1RB_1RF0LG_1LA0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4431_09 : ~halts (TM_from_str "1RB---_1RC0RB_1LD0LE_0RE1LE_0LA0RF_0LG1LA_1LG1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LB_1RD0RE_0LE1RE_0RA0LF_0RG1RA_1RG1RC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4431_10 : ~halts (TM_from_str "1RB0LA_0RC1RF_1LD0LE_0LC1RG_1LA0RB_1LE0LD_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1LF_1RD0RE_0RC1LG_1RA0LB_1RE0RD_0LF---") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4431_11 : ~halts (TM_from_str "1RB0LA_1LC0LE_0RB0LD_0RB---_1RF1LA_0RF1RG_1LE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RE_0LB0RD_0LB---_1LF1RA_0LF1LG_1RE0RB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4431_12 : ~halts (TM_from_str "1RB0LA_1LC0LE_1RF0LD_0RE---_0LC1LA_0RG1LE_0RG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RE_1LF0RD_0LE---_0RC1RA_0LG1RE_0LG0LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4431_13 : ~halts (TM_from_str "1RB0LC_1LA0LF_1RD---_0RD1RE_1LB0LA_1LG1RB_0RB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0RF_1LD---_0LD1LE_1RB0RA_1RG1LB_0LB0RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4431_14 : ~halts (TM_from_str "1RB0LC_1LA0RA_0LD0LG_1RE1LD_1RF1RG_0RE---_0LA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LA_0RD0RG_1LE1RD_1LF1LG_0LE---_0RA0LB") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4431_15 : ~halts (TM_from_str "1RB0LC_1LC0RF_0LC1LD_0LE1RG_1LA0LD_1RE---_0RG0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LF_0RC1RD_0RE1LG_1RA0RD_1LE---_0LG0LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4431_16 : ~halts (TM_from_str "1RB0LD_0RC0RB_0LD0RF_1LE---_0LA1LD_1LA0LG_1LG1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LB_0RD0LF_1RE---_0RA1RD_1RA0RG_1RG1LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4431_17 : ~halts (TM_from_str "1RB0LE_0RC0LG_1RD0RD_1LE1RB_0LG1LF_1LA---_1LC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0RG_1LD0LD_1RE1LB_0RG1RF_1RA---_1RC0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4431_18 : ~halts (TM_from_str "1RB0LE_1RC1RF_1RD1LA_1LA0LC_1LC0LA_0RG1RE_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LF_1LD1RA_1RA0RC_1RC0RA_0LG1LE_0LF---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4431_19 : ~halts (TM_from_str "1RB0LF_0LC1LG_1LC0LD_1LE1LD_0RA---_1RG1LC_1RA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC1RG_1RC0RD_1RE1RD_0LA---_1LG1RC_1LA0LG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4431_20 : ~halts (TM_from_str "1RB0LG_0LC0RB_1RA1LD_1LE0LA_1LB0LF_---1RA_0RD1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0LB_1LA1RD_1RE0RA_1RB0RF_---1LA_0LD1RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4431_21 : ~halts (TM_from_str "1RB0RA_0LC0LB_0RE1LD_1LB1LF_1RA0RG_0LG---_1RG1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0RB_0LE1RD_1RB1RF_1LA0LG_0RG---_1LG1RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4431_22 : ~halts (TM_from_str "1RB0RA_0LC0LB_0RG1LD_1LE1LF_0RF---_1RC1LB_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0RB_0LG1RD_1RE1RF_0LF---_1LC1RB_1LA---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4431_23 : ~halts (TM_from_str "1RB0RA_0LC0LE_0RE1LD_1LB1LF_1RA0LB_1LG---_0RD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0RE_0LE1RD_1RB1RF_1LA0RB_1RG---_0LD0LC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4431_24 : ~halts (TM_from_str "1RB0RC_1LC0LD_1RF0RD_0LE1LD_1LB0RD_0RG0RA_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0RD_1LF0LD_0RE1RD_1RB0LD_0LG0LA_---1LC") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
