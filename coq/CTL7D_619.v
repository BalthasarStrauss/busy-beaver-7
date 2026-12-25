(* CTL7D_619.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 619) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_619_00 : ~halts (TM_from_str "1RB0RD_1LC1LG_1RA0LB_0RE0RB_0RC0LF_1LA---_1LB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1RG_1LA0RB_0LE0LB_0LC0RF_1RA---_1RB0RE") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_619_01 : ~halts (TM_from_str "1RB0RD_1LC1LG_1RA0LB_0RE1RB_1LB0RF_1LG---_0LC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1RG_1LA0RB_0LE1LB_1RB0LF_1RG---_0RC1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_619_02 : ~halts (TM_from_str "1RB0RD_1LC1LG_1RD1LB_1RA0LE_1RC1LF_1LA1LD_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1RG_1LD1RB_1LA0RE_1LC1RF_1RA1RD_---1RD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_619_03 : ~halts (TM_from_str "1RB0RD_1LC1LG_1RD1LB_1RA0LE_1RC1LF_1LA1LD_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1RG_1LD1RB_1LA0RE_1LC1RF_1RA1RD_---1LE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_619_04 : ~halts (TM_from_str "1RB0RD_1LC1LG_1RD1LB_1RA0LE_1RC1LF_1LA1RB_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1RG_1LD1RB_1LA0RE_1LC1RF_1RA1LB_---1RD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_619_05 : ~halts (TM_from_str "1RB0RD_1LC1RA_---0RA_1LE1RG_0LF1LE_1LG0LA_1RC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LA_---0LA_1RE1LG_0RF1RE_1RG0RA_1LC0RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_619_06 : ~halts (TM_from_str "1RB0RD_1LC1RA_0RA0LD_0LE0RE_1LF0LG_1RF1RC_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LA_0LA0RD_0RE0LE_1RF0RG_1LF1LC_---0RC") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_619_07 : ~halts (TM_from_str "1RB0RD_1LC1RA_0RA0LD_0LE1RF_1LF0LG_1RC0RA_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LA_0LA0RD_0RE1LF_1RF0RG_1LC0LA_---0RC") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_619_08 : ~halts (TM_from_str "1RB0RD_1LC1RA_0RE1LD_1LC0RB_0RA1LF_0LG---_0LC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LA_0LE1RD_1RC0LB_0LA1RF_0RG---_0RC0RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_619_09 : ~halts (TM_from_str "1RB0RD_1LC1RA_1LA0LB_1LE1RD_0LF0LA_1LB1LG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LA_1RA0RB_1RE1LD_0RF0RA_1RB1RG_---0RE") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_619_10 : ~halts (TM_from_str "1RB0RD_1LC1RA_1LD0LC_1RA1LE_0LF1LG_1LC1LA_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LA_1RD0RC_1LA1RE_0RF1RG_1RC1RA_---0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_619_11 : ~halts (TM_from_str "1RB0RD_1LC1RA_1LE1LD_0RE0RG_1LA0LF_1LE0LC_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LA_1RE1RD_0LE0LG_1RA0RF_1RE0RC_---1RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_619_12 : ~halts (TM_from_str "1RB0RD_1LC1RA_1LE1RD_1LG1RE_1LF0RB_0LD0LF_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LA_1RE1LD_1RG1LE_1RF0LB_0RD0RF_0RA---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_619_13 : ~halts (TM_from_str "1RB0RD_1LC1RA_1RD0RC_0LE0LA_1LE1LF_1LG---_0RB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LA_1LD0LC_0RE0RA_1RE1RF_1RG---_0LB0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_619_14 : ~halts (TM_from_str "1RB0RD_1LC1RA_1RG1LA_1RE0LB_0LF1RD_---1LG_0RB1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LA_1LG1RA_1LE0RB_0RF1LD_---1RG_0LB1RF") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_619_15 : ~halts (TM_from_str "1RB0RD_1LC1RB_---0LD_1RE0LE_1RF0LB_1LG0LA_1RE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LB_---0RD_1LE0RE_1LF0RB_1RG0RA_1LE1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_619_16 : ~halts (TM_from_str "1RB0RD_1LC1RB_---1LD_1LE1LG_1RF0LE_1RF0RA_1LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LB_---1RD_1RE1RG_1LF0RE_1LF0LA_1RA0RC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_619_17 : ~halts (TM_from_str "1RB0RD_1LC1RB_0LE1LA_1RG0LC_0LF0RB_0LG---_1RD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LB_0RE1RA_1LG0RC_0RF0LB_0RG---_1LD0LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_619_18 : ~halts (TM_from_str "1RB0RD_1LC1RB_1LF1LD_1RB1LE_1RA0LC_1RC0LG_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LB_1RF1RD_1LB1RE_1LA0RC_1LC0RG_---0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_619_19 : ~halts (TM_from_str "1RB0RD_1LC1RB_1RE1LD_0LB0LF_1RG0RA_0RC1LD_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LB_1LE1RD_0RB0RF_1LG0LA_0LC1RD_---1LC") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_619_20 : ~halts (TM_from_str "1RB0RD_1LC1RC_0LF1LA_1RG0RE_1RA1LC_1LD1LF_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LC_0RF1RA_1LG0LE_1LA1RC_1RD1RF_---1LA") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_619_21 : ~halts (TM_from_str "1RB0RD_1LC1RC_0RG1LD_1RE0LB_1RF0LE_0LB---_1RA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LC_0LG1RD_1LE0RB_1LF0RE_0RB---_1LA1LC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_619_22 : ~halts (TM_from_str "1RB0RD_1LC1RC_0RG1LD_1RE0LB_1RF0LE_0LG---_1RA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LC_0LG1RD_1LE0RB_1LF0RE_0RG---_1LA1LC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_619_23 : ~halts (TM_from_str "1RB0RD_1LC1RC_1LD1RA_0LD0LE_1LF1LE_1RF1LG_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LC_1RD1LA_0RD0RE_1RF1RE_1LF1RG_---1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_619_24 : ~halts (TM_from_str "1RB0RD_1LC1RC_1LE1RA_1LA---_1RG0LF_1RE0LE_0LB0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LC_1RE1LA_1RA---_1LG0RF_1LE0RE_0RB0LC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
