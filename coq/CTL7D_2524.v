(* CTL7D_2524.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2524) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2524_00 : ~halts (TM_from_str "1RB0LC_1RC0RD_0LD0LF_0RF1RE_1LA---_1RG1LC_1RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LD_0RD0RF_0LF1LE_1RA---_1LG1RC_1LA1LF") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2524_01 : ~halts (TM_from_str "1RB0LC_1RC0RE_0RD1LG_1LE1RD_1LB1RF_---1LA_1LF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LE_0LD1RG_1RE1LD_1RB1LF_---1RA_1RF0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2524_02 : ~halts (TM_from_str "1RB0LC_1RC0RG_1LA1LD_1LE0RA_0RE0LF_1LC---_1RD0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LG_1RA1RD_1RE0LA_0LE0RF_1RC---_1LD0LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2524_03 : ~halts (TM_from_str "1RB0LC_1RC0RG_1LD0RC_1LA0LE_1LC0LF_1LD---_1RA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LG_1RD0LC_1RA0RE_1RC0RF_1RD---_1LA0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2524_04 : ~halts (TM_from_str "1RB0LC_1RC1LB_1LD1LA_0LB1RE_1RG1RF_1LA0RD_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1RB_1RD1RA_0RB1LE_1LG1LF_1RA0LD_---1LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2524_05 : ~halts (TM_from_str "1RB0LC_1RC1LE_1LD1RB_0LA1LC_1LG0RF_0RB1RE_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1RE_1RD1LB_0RA1RC_1RG0LF_0LB1LE_---1RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2524_06 : ~halts (TM_from_str "1RB0LC_1RC1LG_1RD1LA_0RE0LG_0RF1RC_1LA---_1LC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1RG_1LD1RA_0LE0RG_0LF1LC_1RA---_1RC1RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2524_07 : ~halts (TM_from_str "1RB0LC_1RC1RA_0LD0RF_1RC1LE_0LG1LF_0RA1LD_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LA_0RD0LF_1LC1RE_0RG1RF_0LA1RD_0RF---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2524_08 : ~halts (TM_from_str "1RB0LC_1RC1RD_0LD1LC_1RE0LC_0LE1RF_0RG---_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LD_0RD1RC_1LE0RC_0RE1LF_0LG---_0LA1LG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2524_09 : ~halts (TM_from_str "1RB0LC_1RC1RF_1RD1RE_1LE1RG_1LA0LE_0RG---_1RB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LF_1LD1LE_1RE1LG_1RA0RE_0LG---_1LB0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2524_10 : ~halts (TM_from_str "1RB0LC_1RC1RG_1LC0RD_1RF1LE_0LD0RF_1RA0LE_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LG_1RC0LD_1LF1RE_0RD0LF_1LA0RE_1LC---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2524_11 : ~halts (TM_from_str "1RB0LD_0LC0LG_1LB1LD_1LE1LC_1RF---_0RB0RF_1RE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC0RG_1RB1RD_1RE1RC_1LF---_0LB0LF_1LE0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2524_12 : ~halts (TM_from_str "1RB0LD_0RC---_1RD1RF_1LE1LD_0RC0LE_1RA0RG_0LC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC---_1LD1LF_1RE1RD_0LC0RE_1LA0LG_0RC1LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2524_13 : ~halts (TM_from_str "1RB0LD_0RC0LB_1LD1RC_1RE1LF_0RG0LA_1LA0RD_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0RB_1RD1LC_1LE1RF_0LG0RA_1RA0LD_0LC---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2524_14 : ~halts (TM_from_str "1RB0LD_0RC0LC_1LD1RE_1LA0LA_1RF---_1LF0RG_0LG1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0RC_1RD1LE_1RA0RA_1LF---_1RF0LG_0RG1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2524_15 : ~halts (TM_from_str "1RB0LD_0RC0RA_1LD1LA_1LE0LF_0RB0LA_1RB1LG_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LA_1RD1RA_1RE0RF_0LB0RA_1LB1RG_1LC---") (RWL_mod_FAR 40000 20000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2524_16 : ~halts (TM_from_str "1RB0LD_0RC0RC_1LB1RD_1RE1LG_1LF1RB_0LA1LF_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LC_1RB1LD_1LE1RG_1RF1LB_0RA1RF_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2524_17 : ~halts (TM_from_str "1RB0LD_0RC0RE_1LD0RG_1LA0LF_1RB1LE_0LE0LD_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LE_1RD0LG_1RA0RF_1LB1RE_0RE0RD_1LF---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2524_18 : ~halts (TM_from_str "1RB0LD_0RC0RG_1RD0LE_1LE0RC_1LA0LF_0LD---_1LC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LG_1LD0RE_1RE0LC_1RA0RF_0RD---_1RC0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2524_19 : ~halts (TM_from_str "1RB0LD_0RC1LE_1LD0RG_1LE1RC_0LA1LF_1LB---_1RB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1RE_1RD0LG_1RE1LC_0RA1RF_1RB---_1LB0RA") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2524_20 : ~halts (TM_from_str "1RB0LD_0RC1LF_1RD---_1LE1LD_1LA1RE_0RA1RG_0RF0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1RF_1LD---_1RE1RD_1RA1LE_0LA1LG_0LF0RF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2524_21 : ~halts (TM_from_str "1RB0LD_0RC1RB_1LD1RC_0LE1LF_---1RC_0LG0RG_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LB_1RD1LC_0RE1RF_---1LC_0RG0LG_1RA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2524_22 : ~halts (TM_from_str "1RB0LD_0RC1RB_1LD1RE_1LA0LB_0LE1RF_1LG1LD_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LB_1RD1LE_1RA0RB_0RE1LF_1RG1RD_---1RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2524_23 : ~halts (TM_from_str "1RB0LD_0RC1RE_1LD---_1LA0LA_0LF0RG_1LE1RF_0LB1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LE_1RD---_1RA0RA_0RF0LG_1RE1LF_0RB1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2524_24 : ~halts (TM_from_str "1RB0LD_0RC1RE_1LD0RG_1LA0LA_1LE0RF_1RB1RB_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LE_1RD0LG_1RA0RA_1RE0LF_1LB1LB_---0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
