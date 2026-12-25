(* CTL7D_504.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 504) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_504_00 : ~halts (TM_from_str "1RB0LG_1RC0LF_1RD0RA_1RE1RF_1LF---_1RB1LC_1LA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0RF_1LD0LA_1LE1LF_1RF---_1LB1RC_1RA1RF") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_504_01 : ~halts (TM_from_str "1RB0LG_1RC0LG_0LD1RF_1RA1LE_1LB0LC_0RA---_0LA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0RG_0RD1LF_1LA1RE_1RB0RC_0LA---_0RA0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_504_02 : ~halts (TM_from_str "1RB0LG_1RC0LG_0LD1RF_1RA1LE_1LB0LC_0RA---_0LB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0RG_0RD1LF_1LA1RE_1RB0RC_0LA---_0RB0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_504_03 : ~halts (TM_from_str "1RB0LG_1RC0LG_1LD1LC_1LE0LD_1RF1RG_---0RA_1RE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0RG_1RD1RC_1RE0RD_1LF1LG_---0LA_1LE1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_504_04 : ~halts (TM_from_str "1RB0LG_1RC0LG_1RD1RA_0LE---_0RA0LF_0LG1LF_1RE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0RG_1LD1LA_0RE---_0LA0RF_0RG1RF_1LE1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_504_05 : ~halts (TM_from_str "1RB0LG_1RC0RA_0LD0RE_1LA1RE_0RF---_0LD0RG_1LF0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LA_0RD0LE_1RA1LE_0LF---_0RD0LG_1RF0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_504_06 : ~halts (TM_from_str "1RB0LG_1RC0RA_0RD0LE_1RE0LF_0RF---_0LG1RA_1LA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LA_0LD0RE_1LE0RF_0LF---_0RG1LA_1RA1RC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_504_07 : ~halts (TM_from_str "1RB0LG_1RC0RA_0RD0LF_1RE0RB_1RF---_1LC1LG_1LA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LA_0LD0RF_1LE0LB_1LF---_1RC1RG_1RA1RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_504_08 : ~halts (TM_from_str "1RB0LG_1RC0RA_0RD0RG_0RE0LD_1LF---_1LG0LG_1LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LA_0LD0LG_0LE0RD_1RF---_1RG0RG_1RA0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_504_09 : ~halts (TM_from_str "1RB0LG_1RC0RA_0RD1RA_0RE0RF_0LF1LA_1LG---_0LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LA_0LD1LA_0LE0LF_0RF1RA_1RG---_0RA0RD") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_504_10 : ~halts (TM_from_str "1RB0LG_1RC0RA_0RD1RA_1RE0LA_1RF0LE_1LD---_1RF1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LA_0LD1LA_1LE0RA_1LF0RE_1RD---_1LF1RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_504_11 : ~halts (TM_from_str "1RB0LG_1RC0RA_1LD0RA_---0LE_1LF1LF_1LA0RE_1LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LA_1RD0LA_---0RE_1RF1RF_1RA0LE_1RA0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_504_12 : ~halts (TM_from_str "1RB0LG_1RC0RA_1LD0RA_0RE1LD_---1LF_0LG1LA_1RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LA_1RD0LA_0LE1RD_---1RF_0RG1RA_1LB0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_504_13 : ~halts (TM_from_str "1RB0LG_1RC0RA_1LD0RA_0RE1LD_---1LF_1RF1LA_1RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LA_1RD0LA_0LE1RD_---1RF_1LF1RA_1LB0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_504_14 : ~halts (TM_from_str "1RB0LG_1RC0RA_1LD0RE_1LG0LE_1RC0LF_0LG---_1LA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LA_1RD0LE_1RG0RE_1LC0RF_0RG---_1RA0LC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_504_15 : ~halts (TM_from_str "1RB0LG_1RC0RA_1LD0RE_1RD0LE_1RA0LF_0LD0LB_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LA_1RD0LE_1LD0RE_1LA0RF_0RD0RB_---0LB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_504_16 : ~halts (TM_from_str "1RB0LG_1RC0RA_1LD0RF_0LB0LE_0RA0LD_1RA0RA_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LA_1RD0LF_0RB0RE_0LA0RD_1LA0LA_1LA---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_504_17 : ~halts (TM_from_str "1RB0LG_1RC0RA_1LD0RF_0LB0LE_1RD0LD_1RA0RA_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LA_1RD0LF_0RB0RE_1LD0RD_1LA0LA_1LA---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_504_18 : ~halts (TM_from_str "1RB0LG_1RC0RA_1LD0RF_1LE0LE_1RB0LD_1RG---_1RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LA_1RD0LF_1RE0RE_1LB0RD_1LG---_1LA0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_504_19 : ~halts (TM_from_str "1RB0LG_1RC0RA_1LD0RG_0LB0LE_0RF0LD_1RB---_1RF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LA_1RD0LG_0RB0RE_0LF0RD_1LB---_1LF0LA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_504_20 : ~halts (TM_from_str "1RB0LG_1RC0RA_1LD1LF_---0LE_1LG1LF_1LE0LB_1LA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LA_1RD1RF_---0RE_1RG1RF_1RE0RB_1RA1RC") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_504_21 : ~halts (TM_from_str "1RB0LG_1RC0RA_1LD1LG_1RF0LE_0LF0LE_1RD0RB_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LA_1RD1RG_1LF0RE_0RF0RE_1LD0LB_1RC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_504_22 : ~halts (TM_from_str "1RB0LG_1RC0RA_1LD1RA_0RA0LE_1LB1LF_1RF0LD_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LA_1RD1LA_0LA0RE_1RB1RF_1LF0RD_1LB---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_504_23 : ~halts (TM_from_str "1RB0LG_1RC0RA_1LD1RA_0RG0LE_1LB1LF_1RF0LD_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LA_1RD1LA_0LG0RE_1RB1RF_1LF0RD_1LB---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_504_24 : ~halts (TM_from_str "1RB0LG_1RC0RA_1LD1RA_1LE0LD_1RF1LG_---0LE_1LA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LA_1RD1LA_1RE0RD_1LF1RG_---0RE_1RA0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
