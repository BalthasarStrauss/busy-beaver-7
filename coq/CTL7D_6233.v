(* CTL7D_6233.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6233) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6233_00 : ~halts (TM_from_str "1RB0LG_1LC1RF_1LB1LD_1LE0LE_1LA0LC_1RA0RE_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LF_1RB1RD_1RE0RE_1RA0RC_1LA0LE_---0LA") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6233_01 : ~halts (TM_from_str "1RB0LG_1RC0LC_0RD0RG_1RE0RA_0LF---_1LC1LF_1RA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0RC_0LD0LG_1LE0LA_0RF---_1RC1RF_1LA1RE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6233_02 : ~halts (TM_from_str "1RB0LG_1RC1RA_0LD0RA_0LE1LD_1LF0RG_1RB---_0RB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LA_0RD0LA_0RE1RD_1RF0LG_1LB---_0LB1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6233_03 : ~halts (TM_from_str "1RB0LG_1RC1RB_1LD1LA_0RB0LE_0LF0LD_0RA0LG_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LB_1RD1RA_0LB0RE_0RF0RD_0LA0RG_---0LC") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6233_04 : ~halts (TM_from_str "1RB0LG_1RC1RF_0LD---_1LE1LD_1LA0RG_1RE1RA_0RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LF_0RD---_1RE1RD_1RA0LG_1LE1LA_0LA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6233_05 : ~halts (TM_from_str "1RB0RA_1LC0RG_1LA0LD_1LE0LC_1LF---_0LC0LE_0RA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0LG_1RA0RD_1RE0RC_1RF---_0RC0RE_0LA0LA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6233_06 : ~halts (TM_from_str "1RB0RA_1LC1RA_0RE0LD_1LE1LG_1LF0LC_1RA1LA_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LA_0LE0RD_1RE1RG_1RF0RC_1LA1RA_---0RE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6233_07 : ~halts (TM_from_str "1RB0RA_1LC1RC_1LA0LD_1LE0LE_1LF0RG_0LC0LE_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LC_1RA0RD_1RE0RE_1RF0LG_0RC0RE_1RA---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6233_08 : ~halts (TM_from_str "1RB0RB_1RC0LE_1LD0RB_---1LA_1RB1LF_1RD0LG_0LD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC0RE_1RD0LB_---1RA_1LB1RF_1LD0RG_0RD0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6233_09 : ~halts (TM_from_str "1RB0RC_0LA0RF_1LD0LF_1LE---_0RB1LG_0LA1RA_1LB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RA0LF_1RD0RF_1RE---_0LB1RG_0RA1LA_1RB0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6233_10 : ~halts (TM_from_str "1RB0RC_0LB1RC_1LD0RA_1LE0LD_1LA1LF_---0LG_1LD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RB1LC_1RD0LA_1RE0RD_1RA1RF_---0RG_1RD0RE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6233_11 : ~halts (TM_from_str "1RB0RC_0LC1RE_1RG1RD_1LE0LA_0RF0LF_1LD0RA_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC1LE_1LG1LD_1RE0RA_0LF0RF_1RD0LA_---1LA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6233_12 : ~halts (TM_from_str "1RB0RD_0RC1LE_0RD---_0RE0RB_0RF1LA_1LG0RD_0LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC1RE_0LD---_0LE0LB_0LF1RA_1RG0LD_0RG1LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6233_13 : ~halts (TM_from_str "1RB0RD_1LC---_0LC1RA_0RE1LG_0RB0RF_0RD1LD_1LF0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC---_0RC1LA_0LE1RG_0LB0LF_0LD1RD_1RF0LC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6233_14 : ~halts (TM_from_str "1RB0RD_1LC0LA_0LC1RA_0RE---_0RF0RE_0RB0LG_1LG1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0RA_0RC1LA_0LE---_0LF0LE_0LB0RG_1RG1LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6233_15 : ~halts (TM_from_str "1RB0RD_1LC1LE_0LC1RA_0RE0RF_0RB1LA_0RG0LF_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1RE_0RC1LA_0LE0LF_0LB1RA_0LG0RF_0LD---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6233_16 : ~halts (TM_from_str "1RB0RD_1LC1LE_0LC1RA_1RE0RF_1LF---_0RG0RD_0RB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1RE_0RC1LA_1LE0LF_1RF---_0LG0LD_0LB1RG") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6233_17 : ~halts (TM_from_str "1RB0RD_1LC1LF_0LC1RA_0RB1LE_0RA1LA_1LG1LD_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1RF_0RC1LA_0LB1RE_0LA1RA_1RG1RD_1RA---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6233_18 : ~halts (TM_from_str "1RB0RD_1LC1LG_0LC1RA_0RE1RE_0RB1LF_0RG0RA_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1RG_0RC1LA_0LE1LE_0LB1RF_0LG0LA_---1RA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6233_19 : ~halts (TM_from_str "1RB0RD_1LC1RF_0LC1RA_0RE0RG_0RB1LF_1LD---_1LE0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LF_0RC1LA_0LE0LG_0LB1RF_1RD---_1RE0LD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6233_20 : ~halts (TM_from_str "1RB0RD_1RC0RF_1LD1RA_1RE1LD_---1RF_0LC0LG_0RC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0LF_1RD1LA_1LE1RD_---1LF_0RC0RG_0LC1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6233_21 : ~halts (TM_from_str "1RB0RE_0LC1RF_1LD1RD_0RB0LE_1LA1LF_0LG---_0LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC1LF_1RD1LD_0LB0RE_1RA1RF_0RG---_0RD0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6233_22 : ~halts (TM_from_str "1RB0RE_0RC1RA_1RD0RG_1LE1LF_0RB0LD_0LD0LE_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC1LA_1LD0LG_1RE1RF_0LB0RD_0RD0RE_1LF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6233_23 : ~halts (TM_from_str "1RB0RE_1RC1LF_1LD---_0LD1RA_1LE0LD_0RG0RF_1RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1RF_1RD---_0RD1LA_1RE0RD_0LG0LF_1LE0RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6233_24 : ~halts (TM_from_str "1RB0RF_0RC0LB_1LD1RC_1LE0RF_0RD1LB_1RG1RA_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0RB_1RD1LC_1RE0LF_0LD1RB_1LG1LA_1RB---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
