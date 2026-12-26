(* CTL7D_1551.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1551) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1551_00 : ~halts (TM_from_str "1RB1RD_0RC0RD_0RD1RB_1LE0RC_1LF1LG_0LA0LC_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC0LD_0LD1LB_1RE0LC_1RF1RG_0RA0RC_0RE---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1551_01 : ~halts (TM_from_str "1RB1RD_0RC0RD_1LA0RA_1LE1RB_1LF0LG_0LB0LE_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC0LD_1RA0LA_1RE1LB_1RF0RG_0RB0RE_0RF---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1551_02 : ~halts (TM_from_str "1RB1RD_0RC0RD_1LA1RC_1LE0RE_0LF0LG_0RB0LD_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC0LD_1RA1LC_1RE0LE_0RF0RG_0LB0RD_0RE---") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1551_03 : ~halts (TM_from_str "1RB1RD_0RC0RD_1LD1RE_1LE0RC_1RG1LF_0LB0LD_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC0LD_1RD1LE_1RE0LC_1LG1RF_0RB0RD_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1551_04 : ~halts (TM_from_str "1RB1RD_0RC0RE_0LD0LE_1LE---_1RG0LF_1LB0LA_0RA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC0LE_0RD0RE_1RE---_1LG0RF_1RB0RA_0LA1LA") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1551_05 : ~halts (TM_from_str "1RB1RD_0RC0RE_0LD0LE_1LE---_1RG0LF_1LB0RC_0RA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC0LE_0RD0RE_1RE---_1LG0RF_1RB0LC_0LA1LA") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1551_06 : ~halts (TM_from_str "1RB1RD_0RC0RF_1LD0LA_1LE0RB_1LA0LC_1RG1LA_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC0LF_1RD0RA_1RE0LB_1RA0RC_1LG1RA_---0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1551_07 : ~halts (TM_from_str "1RB1RD_0RC0RF_1LD1RA_0LE---_0LA1LF_0LG0LE_0RE1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC0LF_1RD1LA_0RE---_0RA1RF_0RG0RE_0LE1RB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1551_08 : ~halts (TM_from_str "1RB1RD_0RC0RF_1LD1RG_0LE0LD_1LA1LE_1LA1RB_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC0LF_1RD1LG_0RE0RD_1RA1RE_1RA1LB_0LC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1551_09 : ~halts (TM_from_str "1RB1RD_0RC0RG_0LD---_1LE1RA_1LA0LF_0LB1LF_1RE0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC0LG_0RD---_1RE1LA_1RA0RF_0RB1RF_1LE0LD") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1551_10 : ~halts (TM_from_str "1RB1RD_0RC0RG_0RD---_1LE0LD_0LF0LF_0LA1LG_1LA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC0LG_0LD---_1RE0RD_0RF0RF_0RA1RG_1RA1LA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1551_11 : ~halts (TM_from_str "1RB1RD_0RC0RG_1LB1RD_1RE0RG_1LF---_0LG0LF_0RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC0LG_1RB1LD_1LE0LG_1RF---_0RG0RF_0LA0RE") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1551_12 : ~halts (TM_from_str "1RB1RD_0RC0RG_1LD---_1LE0LD_1RA0LF_0RD1LG_1LA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC0LG_1RD---_1RE0RD_1LA0RF_0LD1RG_1RA1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1551_13 : ~halts (TM_from_str "1RB1RD_0RC0RG_1LD---_1LE0LD_1RF0LF_0RD1LG_1LA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC0LG_1RD---_1RE0RD_1LF0RF_0LD1RG_1RA1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1551_14 : ~halts (TM_from_str "1RB1RD_0RC0RG_1LD0LF_0LE0RB_1RF1LC_1RA0LA_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC0LG_1RD0RF_0RE0LB_1LF1RC_1LA0RA_0RF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1551_15 : ~halts (TM_from_str "1RB1RD_0RC0RG_1LD0LF_0LE0RB_1RF1LC_1RA0LA_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC0LG_1RD0RF_0RE0LB_1LF1RC_1LA0RA_1RB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1551_16 : ~halts (TM_from_str "1RB1RD_0RC0RG_1LD1LC_0LE0RA_0LF1LD_0RA0LC_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC0LG_1RD1RC_0RE0LA_0RF1RD_0LA0RC_1LF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1551_17 : ~halts (TM_from_str "1RB1RD_0RC0RG_1LD1LE_1LE0LG_1RB1LF_1LC---_1LF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC0LG_1RD1RE_1RE0RG_1LB1RF_1RC---_1RF0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1551_18 : ~halts (TM_from_str "1RB1RD_0RC0RG_1LD1LF_0RE0RF_0LG1LF_1RA0LC_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC0LG_1RD1RF_0LE0LF_0RG1RF_1LA0RC_1RC---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1551_19 : ~halts (TM_from_str "1RB1RD_0RC0RG_1LD1LF_1LA1RE_1LC1RF_0LC0RD_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC0LG_1RD1RF_1RA1LE_1RC1LF_0RC0LD_---0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1551_20 : ~halts (TM_from_str "1RB1RD_0RC0RG_1RD0LB_1RE0RG_1LF---_0LG0LF_0RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC0LG_1LD0RB_1LE0LG_1RF---_0RG0RF_0LA0RE") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1551_21 : ~halts (TM_from_str "1RB1RD_0RC0RG_1RD0LE_1LC1RF_1LA0LC_1RA---_1LA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC0LG_1LD0RE_1RC1LF_1RA0RC_1LA---_1RA1LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1551_22 : ~halts (TM_from_str "1RB1RD_0RC0RG_1RD0RB_1LE1LF_0LA0LE_0RE1RF_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC0LG_1LD0LB_1RE1RF_0RA0RE_0LE1LF_0LF---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1551_23 : ~halts (TM_from_str "1RB1RD_0RC1LA_1LB1RD_1RE0RG_1LF---_0LG0LF_0RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC1RA_1RB1LD_1LE0LG_1RF---_0RG0RF_0LA0RE") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1551_24 : ~halts (TM_from_str "1RB1RD_0RC1LA_1RD0LB_1RE0RG_1LF---_0LG0LF_0RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC1RA_1LD0RB_1LE0LG_1RF---_0RG0RF_0LA0RE") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
