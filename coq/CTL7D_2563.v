(* CTL7D_2563.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2563) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2563_00 : ~halts (TM_from_str "1RB0LF_0RC0LC_1LD0RA_1LE---_1LB0LA_0LG1RB_1RD1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0RC_1RD0LA_1RE---_1RB0RA_0RG1LB_1LD1RC") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2563_01 : ~halts (TM_from_str "1RB0LF_0RC0LC_1LD0RG_0LE---_0LG1LF_1LA0LB_1RA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0RC_1RD0LG_0RE---_0RG1RF_1RA0RB_1LA0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2563_02 : ~halts (TM_from_str "1RB0LF_0RC0LD_0RD1RA_1LE0LA_1RE1LA_1LB1LG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0RD_0LD1LA_1RE0RA_1LE1RA_1RB1RG_0RA---") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2563_03 : ~halts (TM_from_str "1RB0LF_0RC0RA_1RD0RD_1RE0RE_1LA1RG_1LA0LE_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LA_1LD0LD_1LE0LE_1RA1LG_1RA0RE_1RA---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2563_04 : ~halts (TM_from_str "1RB0LF_0RC0RE_0LD0RG_1LE---_0LA1LA_1LD1LF_1RB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LE_0RD0LG_1RE---_0RA1RA_1RD1RF_1LB0LA") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2563_05 : ~halts (TM_from_str "1RB0LF_0RC1LB_0LC1RD_0RE0RG_1LF---_1LA0LA_1RB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1RB_0RC1LD_0LE0LG_1RF---_1RA0RA_1LB0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2563_06 : ~halts (TM_from_str "1RB0LF_0RC1LC_0LC1RD_0RE0RG_1LF---_1LA0LA_1LB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1RC_0RC1LD_0LE0LG_1RF---_1RA0RA_1RB0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2563_07 : ~halts (TM_from_str "1RB0LF_0RC1LE_1RD1LD_0LB0RB_0LA0LE_1RC0LG_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1RE_1LD1RD_0RB0LB_0RA0RE_1LC0RG_1LB---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2563_08 : ~halts (TM_from_str "1RB0LF_1LC---_1RE0LD_1LC0LA_1RA0RE_0LG0RC_1RD1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC---_1LE0RD_1RC0RA_1LA0LE_0RG0LC_1LD1RF") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2563_09 : ~halts (TM_from_str "1RB0LF_1LC0LE_0LD1LC_1RA0LA_---0RD_0LG0RB_1RF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0RE_0RD1RC_1LA0RA_---0LD_0RG0LB_1LF1RG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2563_10 : ~halts (TM_from_str "1RB0LF_1LC0LE_1RD0LB_1RA0RC_1LF1LB_---1RG_1LG1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0RE_1LD0RB_1LA0LC_1RF1RB_---1LG_1RG1RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2563_11 : ~halts (TM_from_str "1RB0LF_1LC0LE_1RG1LD_0RB1LA_0RF---_1RD0LD_0LF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0RE_1LG1RD_0LB1RA_0LF---_1LD0RD_0RF1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2563_12 : ~halts (TM_from_str "1RB0LF_1LC0LG_---0LD_1RE1LG_1RA0RA_1LC0RD_0LD1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0RG_---0RD_1LE1RG_1LA0LA_1RC0LD_0RD1RB") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2563_13 : ~halts (TM_from_str "1RB0LF_1LC0RB_0RF0LD_1LE---_0LC0LG_1LG1RB_1LA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LB_0LF0RD_1RE---_0RC0RG_1RG1LB_1RA1LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2563_14 : ~halts (TM_from_str "1RB0LF_1LC0RC_1RD1LA_1RE0LE_1RA0RG_0LD0LA_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LC_1LD1RA_1LE0RE_1LA0LG_0RD0RA_0RE---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2563_15 : ~halts (TM_from_str "1RB0LF_1LC0RC_1RD1LA_1RE1RG_1RA---_0LD0LA_1LC0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LC_1LD1RA_1LE1LG_1LA---_0RD0RA_1RC0LC") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2563_16 : ~halts (TM_from_str "1RB0LF_1LC0RD_0LE1LD_0RB1LA_0RF---_1LG0LD_1RC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LD_0RE1RD_0LB1RA_0LF---_1RG0RD_1LC1RG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2563_17 : ~halts (TM_from_str "1RB0LF_1LC0RE_1LA1LD_1LB1RB_1RD0RD_0LC0LG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LE_1RA1RD_1RB1LB_1LD0LD_0RC0RG_0RE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2563_18 : ~halts (TM_from_str "1RB0LF_1LC0RE_1LF0LD_1LA0RB_0RA1RG_0LD1LB_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LE_1RF0RD_1RA0LB_0LA1LG_0RD1RB_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2563_19 : ~halts (TM_from_str "1RB0LF_1LC0RF_---1LD_1LE0LA_1LA1RE_0RG1RB_1LB1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LF_---1RD_1RE0RA_1RA1LE_0LG1LB_1RB1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2563_20 : ~halts (TM_from_str "1RB0LF_1LC0RG_0LD1LB_1RE0LE_1LA---_1RG0RE_0RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LG_0RD1RB_1LE0RE_1RA---_1LG0LE_0LA0RB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2563_21 : ~halts (TM_from_str "1RB0LF_1LC0RG_1RD1LB_1LE1LD_0LF1RG_1RG---_0RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LG_1LD1RB_1RE1RD_0RF1LG_1LG---_0LA0RB") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2563_22 : ~halts (TM_from_str "1RB0LF_1LC1LG_1LA1RD_0RC0LE_---1RC_1RD0LD_0LF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1RG_1RA1LD_0LC0RE_---1LC_1LD0RD_0RF1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2563_23 : ~halts (TM_from_str "1RB0LF_1LC1RA_0LD1RD_0LE0RB_1LA0LE_0LG0RD_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LA_0RD1LD_0RE0LB_1RA0RE_0RG0LD_0RD---") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2563_24 : ~halts (TM_from_str "1RB0LF_1LC1RA_1RD0LC_1LE0RB_0LB0LE_1RB1RG_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LA_1LD0RC_1RE0LB_0RB0RE_1LB1LG_0LF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
