(* CTL7D_6243.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6243) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6243_00 : ~halts (TM_from_str "1RB0LD_1RC0RB_0RD0RD_1LE0RE_1LA0LF_0LC1LG_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LB_0LD0LD_1RE0LE_1RA0RF_0RC1RG_0LB---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6243_01 : ~halts (TM_from_str "1RB0LD_1RC1LC_1LA0RG_1LB0LE_1RE1LF_---0LC_1RC1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1RC_1RA0LG_1RB0RE_1LE1RF_---0RC_1LC1LE") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6243_02 : ~halts (TM_from_str "1RB0LD_1RC1LE_1LA---_0LD1RA_1LG0RF_0RC0RG_0RB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1RE_1RA---_0RD1LA_1RG0LF_0LC0LG_0LB0LF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6243_03 : ~halts (TM_from_str "1RB0LD_1RC1LE_1LA0RB_0LD1RB_1LF---_0RB0RG_1RE0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1RE_1RA0LB_0RD1LB_1RF---_0LB0LG_1LE0LF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6243_04 : ~halts (TM_from_str "1RB0LE_0RC1LD_1LB1RC_0LA0LF_0RB1LG_0RB1LD_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1RD_1RB1LC_0RA0RF_0LB1RG_0LB1RD_1RF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6243_05 : ~halts (TM_from_str "1RB0LE_1LC0RB_1RA0LD_1LA1LF_0LC0RA_0RE0LG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LB_1LA0RD_1RA1RF_0RC0LA_0LE0RG_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6243_06 : ~halts (TM_from_str "1RB0LE_1RC0RA_0LD1RA_---1LA_0LB1LF_1RB1LG_0LD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LA_0RD1LA_---1RA_0RB1RF_1LB1RG_0RD0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6243_07 : ~halts (TM_from_str "1RB0LF_0LC0RB_1LD1RC_1RE1LB_1LA1RD_---1LG_0LA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0LB_1RD1LC_1LE1RB_1RA1LD_---1RG_0RA0RA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6243_08 : ~halts (TM_from_str "1RB0LF_0RC1LE_1RD1LE_1RE0RF_1LA0RD_1LC1LG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1RE_1LD1RE_1LE0LF_1RA0LD_1RC1RG_0RE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6243_09 : ~halts (TM_from_str "1RB0LF_1LC0LA_0RE0LD_0RB1LD_1RA0RF_1RG1RE_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0RA_0LE0RD_0LB1RD_1LA0LF_1LG1LE_---1LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6243_10 : ~halts (TM_from_str "1RB0LF_1LC0RA_1LC1RD_1LG1LE_---1LA_1RG0LD_0RC0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LA_1RC1LD_1RG1RE_---1RA_1LG0RD_0LC0LG") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6243_11 : ~halts (TM_from_str "1RB0LF_1LC0RA_1RD1LD_1RE1LA_1LG0LD_0LC1LG_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LA_1LD1RD_1LE1RA_1RG0RD_0RC1RG_---0LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6243_12 : ~halts (TM_from_str "1RB0LF_1LC0RB_0RE0LD_1LA1LE_1RB0LC_0LC1LG_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LB_0LE0RD_1RA1RE_1LB0RC_0RC1RG_1RB---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6243_13 : ~halts (TM_from_str "1RB0LF_1LC0RE_1LC1LD_1LA0RE_1LC1RD_0LG---_0RG1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LE_1RC1RD_1RA0LE_1RC1LD_0RG---_0LG1LE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6243_14 : ~halts (TM_from_str "1RB0LF_1LC1RA_1RF0LD_1LE---_0LB0LF_1LG0RC_0RB1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LA_1LF0RD_1RE---_0RB0RF_1RG0LC_0LB1RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6243_15 : ~halts (TM_from_str "1RB0LF_1RC1LC_0RD1RD_1LE1RA_0RC1LA_0LG0LE_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1RC_0LD1LD_1RE1LA_0LC1RA_0RG0RE_0LB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6243_16 : ~halts (TM_from_str "1RB0LG_0LC---_1RA0RD_1LE0LG_0LF0LG_1RF0RC_0RF1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC---_1LA0LD_1RE0RG_0RF0RG_1LF0LC_0LF1RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6243_17 : ~halts (TM_from_str "1RB0LG_0LC0RD_1LA0RD_1LE1RC_0LF1LC_0RF1RD_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0LD_1RA0LD_1RE1LC_0RF1RC_0LF1LD_0RF---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6243_18 : ~halts (TM_from_str "1RB0LG_1RC1RA_1LD0RF_---0LE_1LA0LB_1RC0RF_0LD1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LA_1RD0LF_---0RE_1RA0RB_1LC0LF_0RD1RD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6243_19 : ~halts (TM_from_str "1RB0RA_1LC0RA_---0LD_1LE0RA_1RF0LG_1RD1RE_0LC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0LA_---0RD_1RE0LA_1LF0RG_1LD1LE_0RC1LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6243_20 : ~halts (TM_from_str "1RB0RA_1LC0RB_0RE0LD_1LA1LE_1LG0LF_1RA0LC_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0LB_0LE0RD_1RA1RE_1RG0RF_1LA0RC_1RD---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6243_21 : ~halts (TM_from_str "1RB0RA_1LC1RA_0RE0LD_1LE1LF_1LA1LG_---0LG_1LB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LA_0LE0RD_1RE1RF_1RA1RG_---0RG_1RB0RC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6243_22 : ~halts (TM_from_str "1RB0RA_1LC1RF_1LD0LC_0RE0LD_0LG0RB_1RA0RG_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LF_1RD0RC_0LE0RD_0RG0LB_1LA0LG_1RC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6243_23 : ~halts (TM_from_str "1RB0RA_1LC1RF_1LD0LC_1LE0LD_1LF1RC_1LA1LG_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LF_1RD0RC_1RE0RD_1RF1LC_1RA1RG_---1LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6243_24 : ~halts (TM_from_str "1RB0RA_1RC1RE_1LC0LD_0LD1LA_0RF---_0RG0RF_1RC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC1LE_1RC0RD_0RD1RA_0LF---_0LG0LF_1LC0RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
