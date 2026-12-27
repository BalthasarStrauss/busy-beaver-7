(* CTL7D_2803.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2803) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2803_00 : ~halts (TM_from_str "1RB1RF_1LC0LC_1RG1LD_1RE1LF_---0RD_1RA1LB_1LF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RC_1LG1RD_1LE1RF_---0LD_1LA1RB_1RF1LA") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2803_01 : ~halts (TM_from_str "1RB1RF_1LC0RD_1LA1LC_---1LE_0RA0LC_1RG1RE_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LD_1RA1RC_---1RE_0LA0RC_1LG1LE_1LA0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2803_02 : ~halts (TM_from_str "1RB1RF_1LC0RF_1LD1LC_1RE0LD_1RA1LD_1RG0RD_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LF_1RD1RC_1LE0RD_1LA1RD_1LG0LD_0LA---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2803_03 : ~halts (TM_from_str "1RB1RF_1LC0RG_0LD0LC_1RD1LE_---0LA_0RG1RB_1LD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LG_0RD0RC_1LD1RE_---0RA_0LG1LB_1RD1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2803_04 : ~halts (TM_from_str "1RB1RF_1LC0RG_0LE0LD_1LE0LF_0RA0LB_1RD0RA_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LG_0RE0RD_1RE0RF_0LA0RB_1LD0LA_0LE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2803_05 : ~halts (TM_from_str "1RB1RF_1LC1LA_---0LD_0LE0LE_1RF0LB_1RG1LF_1LE0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RA_---0RD_0RE0RE_1LF0RB_1LG1RF_1RE0LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2803_06 : ~halts (TM_from_str "1RB1RF_1LC1LE_1RD1LC_---1RE_1LA0LB_1LB0RG_0RD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RE_1LD1RC_---1LE_1RA0RB_1RB0LG_0LD0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2803_07 : ~halts (TM_from_str "1RB1RF_1LC1RB_1LG0LD_1LE0LG_0LF0LC_1RG---_0RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LB_1RG0RD_1RE0RG_0RF0RC_1LG---_0LA0LE") (CPS_LRU_FAR 20000 10000 2 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2803_08 : ~halts (TM_from_str "1RB1RF_1LC1RE_1LA1LD_1LC0LC_1LA0RF_0RG1RB_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LE_1RA1RD_1RC0RC_1RA0LF_0LG1LB_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2803_09 : ~halts (TM_from_str "1RB1RF_1LC1RG_0RD0LC_1LE1RD_1LB0RF_0LG0RA_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LG_0LD0RC_1RE1LD_1RB0LF_0RG0LA_---1RC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2803_10 : ~halts (TM_from_str "1RB1RF_1RC0LB_0RD0RG_1RE1LA_1LF0LA_0RC0LE_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RB_0LD0LG_1LE1RA_1RF0RA_0LC0RE_1LF---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2803_11 : ~halts (TM_from_str "1RB1RF_1RC0LB_1LD1RA_1LE0LD_1LB1RG_1LE---_0RC1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RB_1RD1LA_1RE0RD_1RB1LG_1RE---_0LC1LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2803_12 : ~halts (TM_from_str "1RB1RF_1RC0LE_0RD0LA_1RE0LA_1LB0LE_0RG---_0RC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RE_0LD0RA_1LE0RA_1RB0RE_0LG---_0LC0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2803_13 : ~halts (TM_from_str "1RB1RF_1RC0LG_1LD0RA_---1LE_1LB0LB_0RB1RC_0LD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RG_1RD0LA_---1RE_1RB0RB_0LB1LC_0RD1RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2803_14 : ~halts (TM_from_str "1RB1RF_1RC0RD_1LD1LC_1RE0LC_1RB0RA_0LE0RG_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0LD_1RD1RC_1LE0RC_1LB0LA_0RE0LG_---1RB") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2803_15 : ~halts (TM_from_str "1RB1RG_0LC---_1LD1LC_0RE0LG_1RA0LF_1RD0LA_1LF1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC---_1RD1RC_0LE0RG_1LA0RF_1LD0RA_1RF1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2803_16 : ~halts (TM_from_str "1RB1RG_0LC0LE_0LE1LD_1LC---_1RF0LC_0RE0RG_1LB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC0RE_0RE1RD_1RC---_1LF0RC_0LE0LG_1RB0LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2803_17 : ~halts (TM_from_str "1RB1RG_0LC0LE_1LD1RC_1RD0RE_1RA1LF_1LE1RB_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC0RE_1RD1LC_1LD0LE_1LA1RF_1RE1LB_---0LC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2803_18 : ~halts (TM_from_str "1RB1RG_0LC0RA_1RB1LD_1LE0LG_0RE0LF_1LC---_0RB0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC0LA_1LB1RD_1RE0RG_0LE0RF_1RC---_0LB0LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2803_19 : ~halts (TM_from_str "1RB1RG_0LC1LA_1RE0RD_1RC---_1LF0LE_1RA0LE_1RG0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC1RA_1LE0LD_1LC---_1RF0RE_1LA0RE_1LG0LF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2803_20 : ~halts (TM_from_str "1RB1RG_0LC1LB_0LD1LC_1RE1RA_1RF---_0RA1RF_1RC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC1RB_0RD1RC_1LE1LA_1LF---_0LA1LF_1LC0LD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2803_21 : ~halts (TM_from_str "1RB1RG_0LC1LE_0RF1LD_0RE0LB_1LD1RA_1RD1RB_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC1RE_0LF1RD_0LE0RB_1RD1LA_1LD1LB_0LF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2803_22 : ~halts (TM_from_str "1RB1RG_0RC0RA_1RD---_1LE0RF_0LF1LD_1LA1LE_0RB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0LA_1LD---_1RE0LF_0RF1RD_1RA1RE_0LB0RG") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2803_23 : ~halts (TM_from_str "1RB1RG_0RC0RG_1LD0RD_0LE---_1LG0LF_1LA1LE_1RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0LG_1RD0LD_0RE---_1RG0RF_1RA1RE_1LA0RF") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2803_24 : ~halts (TM_from_str "1RB1RG_1LC---_1RE0LD_0LC0LA_0RF1LC_0RA1LF_1LD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC---_1LE0RD_0RC0RA_0LF1RC_0LA1RF_1RD0LC") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
