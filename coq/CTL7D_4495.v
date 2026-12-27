(* CTL7D_4495.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4495) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4495_00 : ~halts (TM_from_str "1RB0LF_0RC0LF_0RD1LE_1LB0RG_1LF---_1RA0LA_1RD1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0RF_0LD1RE_1RB0LG_1RF---_1LA0RA_1LD1LC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4495_01 : ~halts (TM_from_str "1RB0LF_1LC1RE_0RE1RD_---0RE_1LA0RB_0LF1LG_0LC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LE_0LE1LD_---0LE_1RA0LB_0RF1RG_0RC0RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4495_02 : ~halts (TM_from_str "1RB0LF_1RC---_1LD1RE_0RD0RC_1LA0RC_0LF1LG_1LB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC---_1RD1LE_0LD0LC_1RA0LC_0RF1RG_1RB0RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4495_03 : ~halts (TM_from_str "1RB0LF_1RC0LE_1LC0RD_0RG1LE_1RA0RE_0LD1LF_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0RE_1RC0LD_0LG1RE_1LA0LE_0RD1RF_1LB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4495_04 : ~halts (TM_from_str "1RB0LF_1RC0RB_0LD0RD_0RB0LE_1LA1LC_1RE1LG_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LB_0RD0LD_0LB0RE_1RA1RC_1LE1RG_1RF---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4495_05 : ~halts (TM_from_str "1RB0LF_1RC0RD_1LD---_1LG0RE_0LA0RF_1LD1LA_0LE1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LD_1RD---_1RG0LE_0RA0LF_1RD1RA_0RE1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4495_06 : ~halts (TM_from_str "1RB0LG_0RC0LE_1RD0RC_1LD0RB_1LF0LA_1LA1LD_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0RE_1LD0LC_1RD0LB_1RF0RA_1RA1RD_0LE---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4495_07 : ~halts (TM_from_str "1RB0LG_1LC1RE_1LE1LD_1LA---_1LF0RB_0LA0LF_1RF1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LE_1RE1RD_1RA---_1RF0LB_0RA0RF_1LF1RF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4495_08 : ~halts (TM_from_str "1RB0RA_0LC0LE_0RE1LD_1LB1LF_1RA0LB_1LG---_0RD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0RE_0LE1RD_1RB1RF_1LA0RB_1RG---_0LD0RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4495_09 : ~halts (TM_from_str "1RB0RA_0LC0LF_0RE1LD_1LB1LG_1RA0RC_---0LB_1RC1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0RF_0LE1RD_1RB1RG_1LA0LC_---0RB_1LC1RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4495_10 : ~halts (TM_from_str "1RB0RA_0LC0LF_0RE1LD_1LB1LG_1RA1LD_---0LB_1RE0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0RF_0LE1RD_1RB1RG_1LA1RD_---0RB_1LE0LC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4495_11 : ~halts (TM_from_str "1RB0RA_0RC1LA_1LD1RF_0LE---_1RD0LF_1RA0LG_0RC1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC1RA_1RD1LF_0RE---_1LD0RF_1LA0RG_0LC1LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4495_12 : ~halts (TM_from_str "1RB0RA_1LB0RC_1RE0LD_0LC1LC_1RA1RF_1LG---_1LD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RB0LC_1LE0RD_0RC1RC_1LA1LF_1RG---_1RD1RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4495_13 : ~halts (TM_from_str "1RB0RB_1LB1LC_1LA1LD_1RE0LE_---1RF_0RG0RF_0LC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RB1RC_1RA1RD_1LE0RE_---1LF_0LG0LF_0RC0RB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4495_14 : ~halts (TM_from_str "1RB0RC_0RC0RB_1LD0LE_0LA1LC_1LE1LF_0LG---_0RA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC0LB_1RD0RE_0RA1RC_1RE1RF_0RG---_0LA1LC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4495_15 : ~halts (TM_from_str "1RB0RD_1RC0LD_0RD1RG_1LE0LA_0LF---_0RB0LB_0RC1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0RD_0LD1LG_1RE0RA_0RF---_0LB0RB_0LC1LC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4495_16 : ~halts (TM_from_str "1RB0RE_0LC1LC_1LF1LD_1RA0LB_1RD0RA_1LG1RD_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC1RC_1RF1RD_1LA0RB_1LD0LA_1RG1LD_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4495_17 : ~halts (TM_from_str "1RB0RF_0LC0LB_0RF1LD_1LE1LG_0LC---_1RA0RA_1RC1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC0RB_0LF1RD_1RE1RG_0RC---_1LA0LA_1LC1RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4495_18 : ~halts (TM_from_str "1RB0RF_1RC0RB_0LD0LF_1LD0LE_1RA1LE_0RB0RG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LB_0RD0RF_1RD0RE_1LA1RE_0LB0LG_0RD---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4495_19 : ~halts (TM_from_str "1RB1LA_1LA0RC_0RC0RD_1LE0LB_0LE1LF_1LG0LF_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RA0LC_0LC0LD_1RE0RB_0RE1RF_1RG0RF_1RA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4495_20 : ~halts (TM_from_str "1RB1LB_1LC0RE_1RE0LD_0RA1LD_0RF0RG_1LF0RD_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0LE_1LE0RD_0LA1RD_0LF0LG_1RF0LD_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4495_21 : ~halts (TM_from_str "1RB1LB_1LC1LE_0LA1LD_0RE1LC_1LF0RF_1RG0LD_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC1RE_0RA1RD_0LE1RC_1RF0LF_1LG0RD_---1LE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4495_22 : ~halts (TM_from_str "1RB1LC_1RC---_1RD0LC_1RE0LA_1RF0RB_1LD1RG_0RG0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC---_1LD0RC_1LE0RA_1LF0LB_1RD1LG_0LG0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4495_23 : ~halts (TM_from_str "1RB1LD_1LC0LB_0LE1RA_1LG0LC_1RF---_0RF0RD_0LG1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0RB_0RE1LA_1RG0RC_1LF---_0LF0LD_0RG1RB") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4495_24 : ~halts (TM_from_str "1RB1LD_1LC0RE_1RA0LB_1RD1LA_0LA1RF_0RG0RF_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LE_1LA0RB_1LD1RA_0RA1LF_0LG0LF_---1LC") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
