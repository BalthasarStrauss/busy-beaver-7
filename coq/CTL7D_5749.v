(* CTL7D_5749.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5749) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5749_00 : ~halts (TM_from_str "1RB1RE_1LC1LB_1LE1LD_0LB0RG_1LF1RF_0RG1LD_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RB_1RE1RD_0RB0LG_1RF1LF_0LG1RD_---0LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5749_01 : ~halts (TM_from_str "1RB1RE_1LC1LF_0RA0LD_1LB1LC_1LD1RA_0LB1LG_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RF_0LA0RD_1RB1RC_1RD1LA_0RB1RG_---0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5749_02 : ~halts (TM_from_str "1RB1RE_1LC1LF_0RA0LD_1LB1LC_1LD1RA_1LB0LG_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RF_0LA0RD_1RB1RC_1RD1LA_1RB0RG_---0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5749_03 : ~halts (TM_from_str "1RB1RE_1LC1LG_1RA0LD_0LB0LD_0RF0RE_1RA1RF_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RG_1LA0RD_0RB0RD_0LF0LE_1LA1LF_---0RE") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5749_04 : ~halts (TM_from_str "1RB1RE_1LC1RD_0LE1RB_0RE0RD_1LF0RG_0LB0LA_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LD_0RE1LB_0LE0LD_1RF0LG_0RB0RA_1RB---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5749_05 : ~halts (TM_from_str "1RB1RE_1RC1RG_1RD1LC_0LC1RA_1LB0LF_0RA1LF_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC1LG_1LD1RC_0RC1LA_1RB0RF_0LA1RF_---0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5749_06 : ~halts (TM_from_str "1RB1RF_0LC0LB_0RE1LD_0RE1LB_1LF0RF_1RG---_0LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC0RB_0LE1RD_0LE1RB_1RF0LF_1LG---_0RD0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5749_07 : ~halts (TM_from_str "1RB1RF_0RC0RE_1LD---_0LD1RA_1LE0RA_1LG0LG_0RB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0LE_1RD---_0RD1LA_1RE0LA_1RG0RG_0LB0LG") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5749_08 : ~halts (TM_from_str "1RB1RF_0RC0RE_1LD0RF_0LD0RA_0LC0RB_1LF1LG_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0LE_1RD0LF_0RD0LA_0RC0LB_1RF1RG_1RA---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5749_09 : ~halts (TM_from_str "1RB1RF_1LC---_0LE0LD_1RC0LC_0RF0RB_0RG1RF_0LA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC---_0RE0RD_1LC0RC_0LF0LB_0LG1LF_0RA1LA") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5749_10 : ~halts (TM_from_str "1RB1RF_1LC0LA_---0LD_1LE1LG_1RF0RA_1RA0RF_1LF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RA_---0RD_1RE1RG_1LF0LA_1LA0LF_1RF0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5749_11 : ~halts (TM_from_str "1RB1RF_1LC1RA_1LF0LD_0RE0LB_1LF0LC_0RB0LG_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LA_1RF0RD_0LE0RB_1RF0RC_0LB0RG_---0LD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5749_12 : ~halts (TM_from_str "1RB1RF_1LC1RE_0RE1LD_0LC0RF_1RF1LG_1RA0LD_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LE_0LE1RD_0RC0LF_1LF1RG_1LA0RD_---1RB") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5749_13 : ~halts (TM_from_str "1RB1RF_1RC0RF_1RD0LA_1LE0LD_0LA0LD_0RG---_1RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0LF_1LD0RA_1RE0RD_0RA0RD_0LG---_1LA0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5749_14 : ~halts (TM_from_str "1RB1RG_0RC0RB_1LD1LE_0LD1LA_1LF1RG_1LE1LB_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0LB_1RD1RE_0RD1RA_1RF1LG_1RE1RB_---1LA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5749_15 : ~halts (TM_from_str "1RB1RG_0RC1LF_1RD1RC_1LE0LB_---1LB_0LA0LD_0RA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC1RF_1LD1LC_1RE0RB_---1RB_0RA0RD_0LA0LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5749_16 : ~halts (TM_from_str "1RB1RG_1LC0LC_0LD0LB_0RE1LB_0RF1RF_0RA1RE_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RC_0RD0RB_0LE1RB_0LF1LF_0LA1LE_1LF---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5749_17 : ~halts (TM_from_str "1RB1RG_1LC0RA_1RG0LD_0LE1LC_1RF0LG_1RA---_1RE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LA_1LG0RD_0RE1RC_1LF0RG_1LA---_1LE0RG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5749_18 : ~halts (TM_from_str "1RB1RG_1LC0RA_1RG0LD_0LE1LC_1RF0RB_1RA---_1RE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LA_1LG0RD_0RE1RC_1LF0LB_1LA---_1LE0RG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5749_19 : ~halts (TM_from_str "1RB1RG_1LC1LE_0RD0LB_---0RA_1LB1RF_1RB0LA_0RE0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RE_0LD0RB_---0LA_1RB1LF_1LB0RA_0LE0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5749_20 : ~halts (TM_from_str "1RB1RG_1LC1RF_1RE0LD_0LB0RC_0RA0RF_0LC0LD_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LF_1LE0RD_0RB0LC_0LA0LF_0RC0RD_1LF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5749_21 : ~halts (TM_from_str "1RB1RG_1LC1RF_1RE0LD_0LB0RC_0RA1RE_0LC1RF_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LF_1LE0RD_0RB0LC_0LA1LE_0RC1LF_1LF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5749_22 : ~halts (TM_from_str "1RB1RG_1RC0LD_1RD1RA_1LB1LE_0RF0RB_0RA1RF_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RD_1LD1LA_1RB1RE_0LF0LB_0LA1LF_0LC---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5749_23 : ~halts (TM_from_str "1RB1RG_1RC0RF_1LD0LB_0LC0LE_1LE1RA_0RB0RG_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LF_1RD0RB_0RC0RE_1RE1LA_0LB0LG_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5749_24 : ~halts (TM_from_str "1RB1RG_1RC0RF_1LD1RF_0RB0LE_0LA0LC_0RG1RC_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LF_1RD1LF_0LB0RE_0RA0RC_0LG1LC_0RD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
