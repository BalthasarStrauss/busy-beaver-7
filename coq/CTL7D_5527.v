(* CTL7D_5527.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5527) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5527_00 : ~halts (TM_from_str "1RB0RF_0LB0RC_1LD0RE_1LA0LD_1LC---_0RG1RG_0LC1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RB0LC_1RD0LE_1RA0RD_1RC---_0LG1LG_0RC1LF") (RWL_mod_FAR 40000 20000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5527_01 : ~halts (TM_from_str "1RB0RF_0LC---_1RA0RD_0RE0LG_1RF1RE_1LD0RA_1LC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC---_1LA0LD_0LE0RG_1LF1LE_1RD0LA_1RC0RD") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5527_02 : ~halts (TM_from_str "1RB0RF_0LC0RA_1RC1LD_1LE0RB_0LC0LF_1LA0LG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC0LA_1LC1RD_1RE0LB_0RC0RF_1RA0RG_0RD---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5527_03 : ~halts (TM_from_str "1RB0RF_0RC---_0RD0LF_1LE1RD_0LA1LG_0RG0LB_1LC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC---_0LD0RF_1RE1LD_0RA1RG_0LG0RB_1RC0RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5527_04 : ~halts (TM_from_str "1RB0RF_0RC0RE_1LD---_0LD1RA_1LE0RA_0RB0RG_0RF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0LE_1RD---_0RD1LA_1RE0LA_0LB0LG_0LF0LA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5527_05 : ~halts (TM_from_str "1RB0RF_0RC0RE_1LD---_0LD1RA_1LE0RA_0RG0LF_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0LE_1RD---_0RD1LA_1RE0LA_0LG0RF_0LB---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5527_06 : ~halts (TM_from_str "1RB0RF_0RC0RE_1LD0RF_0LD1RA_1LE0RC_1RG0RB_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0LE_1RD0LF_0RD1LA_1RE0LC_1LG0LB_1RA---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5527_07 : ~halts (TM_from_str "1RB0RF_0RC0RE_1LD0RG_0LD1RA_1LE0RA_1LB0RB_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0LE_1RD0LG_0RD1LA_1RE0LA_1RB0LB_0LB---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5527_08 : ~halts (TM_from_str "1RB0RF_0RC1LE_1RD1RC_0LB0LA_1LB0LB_1RG---_0RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC1RE_1LD1LC_0RB0RA_1RB0RB_1LG---_0LA0RD") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5527_09 : ~halts (TM_from_str "1RB0RF_1LC0LB_0LD0LB_1RE1RG_1RA0RG_1RD0LC_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RB_0RD0RB_1LE1LG_1LA0LG_1LD0RC_0LF---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5527_10 : ~halts (TM_from_str "1RB0RF_1LC0RD_0LE1RB_1LB0RB_1LF0LC_1LG1RA_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LD_0RE1LB_1RB0LB_1RF0RC_1RG1LA_1LD---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5527_11 : ~halts (TM_from_str "1RB0RF_1LC1LB_0RA1LD_1LE1RF_0LF0LG_0RG0RD_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RB_0LA1RD_1RE1LF_0RF0RG_0LG0LD_0RC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5527_12 : ~halts (TM_from_str "1RB0RF_1LC1LF_1RA0LD_1LE0LG_1LA0RA_0RA0LB_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RF_1LA0RD_1RE0RG_1RA0LA_0LA0RB_0RB---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5527_13 : ~halts (TM_from_str "1RB0RF_1LC1RA_0LE0LD_1LC1LF_1LF1LG_0RB0LC_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LA_0RE0RD_1RC1RF_1RF1RG_0LB0RC_1LF---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5527_14 : ~halts (TM_from_str "1RB0RF_1LC1RF_0LD0LC_1LE1LG_0RA---_0RB1LA_0RG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LF_0RD0RC_1RE1RG_0LA---_0LB1RA_0LG0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5527_15 : ~halts (TM_from_str "1RB0RF_1LC1RF_1RC0LD_0RE1LC_1RA---_0RD0RG_1LG0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LF_1LC0RD_0LE1RC_1LA---_0LD0LG_1RG0LF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5527_16 : ~halts (TM_from_str "1RB0RF_1RC---_1LD1RG_0RF0LE_0LD0LC_0LA0RG_0RB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC---_1RD1LG_0LF0RE_0RD0RC_0RA0LG_0LB0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5527_17 : ~halts (TM_from_str "1RB0RF_1RC0LF_1LD0RA_1LG0LE_0RE1LB_0LA0RG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0RF_1RD0LA_1RG0RE_0LE1RB_0RA0LG_0RD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5527_18 : ~halts (TM_from_str "1RB0RF_1RC1LE_0RD0RC_1LE1LG_0LE1RA_1LG1LC_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1RE_0LD0LC_1RE1RG_0RE1LA_1RG1RC_1RF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5527_19 : ~halts (TM_from_str "1RB0RG_0LC0RD_---1LA_0RE1RD_1LF0LA_1LE1RG_1LF1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC0LD_---1RA_0LE1LD_1RF0RA_1RE1LG_1RF1RB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5527_20 : ~halts (TM_from_str "1RB0RG_0RC0LE_1LC0LD_1RA1LD_0RB1LF_0LE1LE_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0RE_1RC0RD_1LA1RD_0LB1RF_0RE1RE_---0LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5527_21 : ~halts (TM_from_str "1RB0RG_0RC0RE_1LD---_0LD1RA_1LE0RF_0RA1LF_1LA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0LE_1RD---_0RD1LA_1RE0LF_0LA1RF_1RA0LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5527_22 : ~halts (TM_from_str "1RB0RG_0RC1LD_1LB1RC_1LE0LE_0LA1LF_0LG1LB_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1RD_1RB1LC_1RE0RE_0RA1RF_0RG1RB_0LC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5527_23 : ~halts (TM_from_str "1RB0RG_0RC1RF_1LD1RB_0LE0LD_1RA1LF_0LD0RA_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1LF_1RD1LB_0RE0RD_1LA1RF_0RD0LA_0LC---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5527_24 : ~halts (TM_from_str "1RB0RG_1LC0RA_1RB0LD_0LE0LB_0RF1LD_0RB---_0RE1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LA_1LB0RD_0RE0RB_0LF1RD_0LB---_0LE1LE") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
