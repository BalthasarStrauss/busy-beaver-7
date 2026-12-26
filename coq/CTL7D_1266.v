(* CTL7D_1266.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1266) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1266_00 : ~halts (TM_from_str "1RB0LG_0RC1RA_1LD0LC_0LE0RB_1LA1LF_0LD0LE_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LA_1RD0RC_0RE0LB_1RA1RF_0RD0RE_0LF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1266_01 : ~halts (TM_from_str "1RB0LG_1LC---_1LG0RD_0LE1LD_1RF0LF_0RC1LA_1RD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC---_1RG0LD_0RE1RD_1LF0RF_0LC1RA_1LD0LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1266_02 : ~halts (TM_from_str "1RB0LG_1LC0LD_1RE1LA_0RC1RD_1RF1RB_1RA---_0LE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0RD_1LE1RA_0LC1LD_1LF1LB_1LA---_0RE0RA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1266_03 : ~halts (TM_from_str "1RB0LG_1LC0LE_0LF1LD_1LE1LC_1LC0RF_1RA0LA_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0RE_0RF1RD_1RE1RC_1RC0LF_1LA0RA_---0LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1266_04 : ~halts (TM_from_str "1RB0LG_1LC0RA_1LE0LD_1RD0RB_1LG1LF_---0LD_1LA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LA_1RE0RD_1LD0LB_1RG1RF_---0RD_1RA0RA") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1266_05 : ~halts (TM_from_str "1RB0LG_1LC0RA_1LE0RD_1LF1RC_---0LD_1LG1LC_1LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LA_1RE0LD_1RF1LC_---0RD_1RG1RC_1RA0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1266_06 : ~halts (TM_from_str "1RB0LG_1LC0RC_0RD1LA_1LE0LD_0LF0LD_1RB1RD_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LC_0LD1RA_1RE0RD_0RF0RD_1LB1LD_---0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1266_07 : ~halts (TM_from_str "1RB0LG_1LC0RC_1RF0LD_1LE0LE_1RB0LA_1RB0RA_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LC_1LF0RD_1RE0RE_1LB0RA_1LB0LA_1LE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1266_08 : ~halts (TM_from_str "1RB0LG_1LC0RD_0RA1LD_0LC1RE_0RF0LA_1LA---_0LD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LD_0LA1RD_0RC1LE_0LF0RA_1RA---_0RD0LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1266_09 : ~halts (TM_from_str "1RB0LG_1LC0RE_1RB1LD_0LE0LC_1RF1LA_1RB1RB_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LE_1LB1RD_0RE0RC_1LF1RA_1LB1LB_---1RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1266_10 : ~halts (TM_from_str "1RB0LG_1LC0RF_---1LD_1LE0LF_0RF0LD_1RB1LA_1LB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LF_---1RD_1RE0RF_0LF0RD_1LB1RA_1RB0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1266_11 : ~halts (TM_from_str "1RB0LG_1LC0RF_0LD0LB_1RE---_1LF1RE_0RB1LA_1LE0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LF_0RD0RB_1LE---_1RF1LE_0LB1RA_1RE0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1266_12 : ~halts (TM_from_str "1RB0LG_1LC1LA_0LD0LC_1RD0RE_1LF1RE_0RF1LB_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1RA_0RD0RC_1LD0LE_1RF1LE_0LF1RB_---1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1266_13 : ~halts (TM_from_str "1RB0LG_1LC1RA_0LD1RD_0LE0RB_1LF0RF_0RG---_0LC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LA_0RD1LD_0RE0LB_1RF0LF_0LG---_0RC1RA") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1266_14 : ~halts (TM_from_str "1RB0LG_1LC1RF_1RD0LB_0LE0RC_1RA0RE_1LG0RG_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LF_1LD0RB_0RE0LC_1LA0LE_1RG0LG_---1RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1266_15 : ~halts (TM_from_str "1RB0LG_1RC0LB_1RD---_1RE0LA_1RF0LA_1LG0RA_0RC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0RB_1LD---_1LE0RA_1LF0RA_1RG0LA_0LC1RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1266_16 : ~halts (TM_from_str "1RB0LG_1RC0LG_0LD0RA_1RE1LD_---0RF_1RC1LC_0LB1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0RG_0RD0LA_1LE1RD_---0LF_1LC1RC_0RB1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1266_17 : ~halts (TM_from_str "1RB0LG_1RC0LG_0RD---_1RE1LG_0RF0LF_1RG1RA_1LE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0RG_0LD---_1LE1RG_0LF0RF_1LG1LA_1RE0RA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1266_18 : ~halts (TM_from_str "1RB0LG_1RC0RA_1LD1RG_0RA0LE_0LD1LF_0LD---_0LG1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LA_1RD1LG_0LA0RE_0RD1RF_0RD---_0RG1RA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1266_19 : ~halts (TM_from_str "1RB0LG_1RC0RA_1RD1RA_1RE1LD_0RF1RB_0LG---_1LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LA_1LD1LA_1LE1RD_0LF1LB_0RG---_1RA0RD") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1266_20 : ~halts (TM_from_str "1RB0LG_1RC0RC_1LD0RA_0LB1LE_1LF1RE_1LA0LF_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LC_1RD0LA_0RB1RE_1RF1LE_1RA0RF_1RF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1266_21 : ~halts (TM_from_str "1RB0LG_1RC1LC_1RD1RA_0LE---_0RA0LF_0LG1LF_1RE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1RC_1LD1LA_0RE---_0LA0RF_0RG1RF_1LE1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1266_22 : ~halts (TM_from_str "1RB0LG_1RC1RB_1LD0RA_1RA1LE_---0LF_0LD0LD_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LB_1RD0LA_1LA1RE_---0RF_0RD0RD_1RA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1266_23 : ~halts (TM_from_str "1RB0LG_1RC1RF_1LD---_0RB0RE_0LE1LA_1LE0RG_1RD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LF_1RD---_0LB0LE_0RE1RA_1RE0LG_1LD1RG") (RWL_mod_FAR 40000 20000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1266_24 : ~halts (TM_from_str "1RB0RA_0LC0LE_1LC0LD_1LE1RG_1LF1LC_0RF1RD_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0RE_1RC0RD_1RE1LG_1RF1RC_0LF1LD_0LA---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
