(* CTL7D_245.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 245) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_245_00 : ~halts (TM_from_str "1RB0LB_1LC1LE_1LA1LD_1LB1RE_0LB0RF_0RG1RC_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1RE_1RA1RD_1RB1LE_0RB0LF_0LG1LC_---1RA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_245_01 : ~halts (TM_from_str "1RB0LB_1LC1LE_1LA1LD_1LB1RE_0LB0RF_0RG1RC_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1RE_1RA1RD_1RB1LE_0RB0LF_0LG1LC_---1LC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_245_02 : ~halts (TM_from_str "1RB0LB_1LC1LE_1LA1LD_1LB1RE_1RG0RF_0RG1RC_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1RE_1RA1RD_1RB1LE_1LG0LF_0LG1LC_---1RA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_245_03 : ~halts (TM_from_str "1RB0LB_1LC1LF_0LA0LD_0LE0LC_1LA0RG_---1RE_0RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1RF_0RA0RD_0RE0RC_1RA0LG_---1LE_0LA1LD") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_245_04 : ~halts (TM_from_str "1RB0LB_1LC1LF_0LD0LC_1RD0RE_1LB1RE_1LG1LA_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1RF_0RD0RC_1LD0LE_1RB1LE_1RG1RA_---0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_245_05 : ~halts (TM_from_str "1RB0LB_1LC1LF_0RD0LC_0LB1RE_0RB---_1RG1LF_1RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1RF_0LD0RC_0RB1LE_0LB---_1LG1RF_1LA1LG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_245_06 : ~halts (TM_from_str "1RB0LB_1LC1LF_1RD0LB_0RG1RE_0RF---_0LC0LG_1RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1RF_1LD0RB_0LG1LE_0LF---_0RC0RG_1LA1LD") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_245_07 : ~halts (TM_from_str "1RB0LB_1LC1LF_1RD1LC_1RE0RC_1LA0LA_1LG1RE_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1RF_1LD1RC_1LE0LC_1RA0RA_1RG1LE_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_245_08 : ~halts (TM_from_str "1RB0LB_1LC1LF_1RD1LC_1RE0RC_1LA0LA_1LG1RG_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1RF_1LD1RC_1LE0LC_1RA0RA_1RG1LG_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_245_09 : ~halts (TM_from_str "1RB0LB_1LC1LF_1RD1LC_1RE0RC_1LA1LF_1LG1RG_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1RF_1LD1RC_1LE0LC_1RA1RF_1RG1LG_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_245_10 : ~halts (TM_from_str "1RB0LB_1LC1LG_---1RD_1LF0RE_1RD1RA_1LE0LD_0LF1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1RG_---1LD_1RF0LE_1LD1LA_1RE0RD_0RF1RC") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_245_11 : ~halts (TM_from_str "1RB0LB_1LC1LG_1LF0LD_1RE1LD_0RD0RC_0LA---_1RC1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1RG_1RF0RD_1LE1RD_0LD0LC_0RA---_1LC1RC") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_245_12 : ~halts (TM_from_str "1RB0LB_1LC1LG_1RD1LC_1RE0RC_1LF0LA_---0LB_1LE1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1RG_1LD1RC_1LE0LC_1RF0RA_---0RB_1RE1LE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_245_13 : ~halts (TM_from_str "1RB0LB_1LC1RC_0RE0LD_1LB0LA_0LF0RF_1RG1RC_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LC_0LE0RD_1RB0RA_0RF0LF_1LG1LC_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_245_14 : ~halts (TM_from_str "1RB0LB_1LC1RE_0LA0LD_1LA0LF_0RF---_0RG0RC_0RC1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LE_0RA0RD_1RA0RF_0LF---_0LG0LC_0LC1LE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_245_15 : ~halts (TM_from_str "1RB0LB_1LC1RE_0LA1LD_1RE1LE_1LA0RF_1RG1LF_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LE_0RA1RD_1LE1RE_1RA0LF_1LG1RF_---0LB") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_245_16 : ~halts (TM_from_str "1RB0LB_1LC1RE_0RE0LD_0LC1LF_0RA1RA_1LC0LG_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LE_0LE0RD_0RC1RF_0LA1LA_1RC0RG_---1LE") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_245_17 : ~halts (TM_from_str "1RB0LB_1LC1RE_1LD0LC_1RA0LD_0RF---_1RF1RG_0RD1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LE_1RD0RC_1LA0RD_0LF---_1LF1LG_0LD1LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_245_18 : ~halts (TM_from_str "1RB0LB_1LC1RE_1RA0LD_0LB0RG_0RF---_0LA0RD_1LB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LE_1LA0RD_0RB0LG_0LF---_0RA0LD_1RB1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_245_19 : ~halts (TM_from_str "1RB0LB_1LC1RE_1RE0LD_1LA1RD_0RA1RF_0RG---_0RD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LE_1LE0RD_1RA1LD_0LA1LF_0LG---_0LD0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_245_20 : ~halts (TM_from_str "1RB0LB_1LC1RE_1RG0LD_1RA0LA_0RF---_0LA1RC_1RB0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LE_1LG0RD_1LA0RA_0LF---_0RA1LC_1LB0LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_245_21 : ~halts (TM_from_str "1RB0LB_1LC1RF_---0LD_0LE1LD_1RA1LE_1RA0RG_0LC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LF_---0RD_0RE1RD_1LA1RE_1LA0LG_0RC1LG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_245_22 : ~halts (TM_from_str "1RB0LB_1LC1RF_---0LD_0LE1LG_0RF0LD_0RA1RA_1LE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LF_---0RD_0RE1RG_0LF0RD_0LA1LA_1RE0LA") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_245_23 : ~halts (TM_from_str "1RB0LB_1LC1RF_---0LD_1LE0LG_1RB1RB_0RG1LD_1LA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LF_---0RD_1RE0RG_1LB1LB_0LG1RD_1RA1LG") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_245_24 : ~halts (TM_from_str "1RB0LB_1LC1RF_1RA0LD_0LE0LG_0RC0RG_0RG---_1RC1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LF_1LA0RD_0RE0RG_0LC0LG_0LG---_1LC1RD") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
