(* CTL7D_5214.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5214) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5214_00 : ~halts (TM_from_str "1RB0LB_1LC0RD_1LD1LC_0RE1RG_1RF0LE_1RA---_1LC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LD_1RD1RC_0LE1LG_1LF0RE_1LA---_1RC0RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5214_01 : ~halts (TM_from_str "1RB0LB_1LC0RD_1LD1LC_1RE1RF_1RG1RA_1LC0LF_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LD_1RD1RC_1LE1LF_1LG1LA_1RC0RF_1RA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5214_02 : ~halts (TM_from_str "1RB0LB_1LC0RE_0LA0LD_1RA1LG_1LF0RD_0RC---_0RA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LE_0RA0RD_1LA1RG_1RF0LD_0LC---_0LA1RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5214_03 : ~halts (TM_from_str "1RB0LB_1LC1LD_1LE0RB_0RA1RG_0RF0LA_1RC1RD_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1RD_1RE0LB_0LA1LG_0LF0RA_1LC1LD_0LE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5214_04 : ~halts (TM_from_str "1RB0LB_1RC0LA_1RD0RF_1LE0RB_1RD1LB_0RG1RA_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RA_1LD0LF_1RE0LB_1LD1RB_0LG1LA_0LD---") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5214_05 : ~halts (TM_from_str "1RB0LB_1RC0RA_1RD0RA_1LE0RF_1LB0LE_1RG---_1LG1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0LA_1LD0LA_1RE0LF_1RB0RE_1LG---_1RG1LC") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5214_06 : ~halts (TM_from_str "1RB0LB_1RC0RE_0LD1LE_---1LC_1LF0RF_1LG1LA_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0LE_0RD1RE_---1RC_1RF0LF_1RG1RA_0RA1RG") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5214_07 : ~halts (TM_from_str "1RB0LB_1RC0RE_1LD0RG_---1LE_1LG0RF_0RC1LG_0LA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0LE_1RD0LG_---1RE_1RG0LF_0LC1RG_0RA1RA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5214_08 : ~halts (TM_from_str "1RB0LB_1RC0RE_1LD1RB_---1LE_1LG0RF_0RC1LG_0LA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0LE_1RD1LB_---1RE_1RG0LF_0LC1RG_0RA1RA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5214_09 : ~halts (TM_from_str "1RB0LB_1RC1LF_1RD1RF_1LE1LD_1RC0RD_0LD0RG_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1RF_1LD1LF_1RE1RD_1LC0LD_0RD0LG_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5214_10 : ~halts (TM_from_str "1RB0LB_1RC1RD_0RD---_1LE0RA_1LA1LF_0LG0RG_1LE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1LD_0LD---_1RE0LA_1RA1RF_0RG0LG_1RE0RG") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5214_11 : ~halts (TM_from_str "1RB0LC_0LC0LD_1RB1RD_1RE1LF_1RF0RG_1LD1LC_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC0RD_1LB1LD_1LE1RF_1LF0LG_1RD1RC_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5214_12 : ~halts (TM_from_str "1RB0LC_0RC0RA_0LD1LF_1LE---_0LF0LA_1RG0LE_0RA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LA_0RD1RF_1RE---_0RF0RA_1LG0RE_0LA1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5214_13 : ~halts (TM_from_str "1RB0LC_0RC0RG_1RD0LF_1RE1RA_1LF1RB_1LA0LC_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LG_1LD0RF_1LE1LA_1RF1LB_1RA0RC_1LB---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5214_14 : ~halts (TM_from_str "1RB0LC_0RC1RF_1LD0LE_0LE0LA_1RA1LA_0RG---_1LG0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1LF_1RD0RE_0RE0RA_1LA1RA_0LG---_1RG0LD") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5214_15 : ~halts (TM_from_str "1RB0LC_1LA0RC_0LD0RF_1LE0LG_1LA1LF_1LB1RD_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LC_0RD0LF_1RE0RG_1RA1RF_1RB1LD_---0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5214_16 : ~halts (TM_from_str "1RB0LC_1LA1RE_0LD0LA_0RE1LG_0RF1RE_1RB0LE_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LE_0RD0RA_0LE1RG_0LF1LE_1LB0RE_---0RF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5214_17 : ~halts (TM_from_str "1RB0LC_1LA1RE_1LD0LG_1LE1LF_1RF0RA_1LA0RE_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LE_1RD0RG_1RE1RF_1LF0LA_1RA0LE_---1RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5214_18 : ~halts (TM_from_str "1RB0LC_1LA1RE_1LD1LG_1LE1LF_1RF0RA_1LA0RE_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LE_1RD1RG_1RE1RF_1LF0LA_1RA0LE_---0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5214_19 : ~halts (TM_from_str "1RB0LC_1LA1RG_0LD0LF_1RE1LG_1RB---_0RG0RA_0RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LG_0RD0RF_1LE1RG_1LB---_0LG0LA_0LA0LD") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5214_20 : ~halts (TM_from_str "1RB0LC_1LC0LD_1RB1LB_0LA0LE_1RF---_0RG0LD_0RD1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0RD_1LB1RB_0RA0RE_1LF---_0LG0RD_0LD1LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5214_21 : ~halts (TM_from_str "1RB0LC_1LC0LE_1LD1LC_1LA0LF_1RG0RF_1RE0RA_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0RE_1RD1RC_1RA0RF_1LG0LF_1LE0LA_---1RA") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5214_22 : ~halts (TM_from_str "1RB0LC_1LC0RF_1RB1LD_1LE1LA_1RC1LE_0RG0LE_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LF_1LB1RD_1RE1RA_1LC1RE_0LG0RE_---0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5214_23 : ~halts (TM_from_str "1RB0LC_1RC0LE_0RD0RC_1RE0RA_1LB1LF_0LG0LD_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0RE_0LD0LC_1LE0LA_1RB1RF_0RG0RD_0RE---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5214_24 : ~halts (TM_from_str "1RB0LC_1RC0LE_1LD0RB_1LA0LD_1RB0RF_1RG---_0RD1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0RE_1RD0LB_1RA0RD_1LB0LF_1LG---_0LD1LE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
