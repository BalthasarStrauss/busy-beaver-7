(* CTL7D_6709.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6709) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6709_00 : ~halts (TM_from_str "1RB0RD_0RC0RG_1RD0RG_1LA0LE_1LF1RB_0LD0LE_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC0LG_1LD0LG_1RA0RE_1RF1LB_0RD0RE_1LE---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6709_01 : ~halts (TM_from_str "1RB0RD_1LC0LA_1LD1LA_1RA0LE_0LF---_1LG0RD_0LC0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0RA_1RD1RA_1LA0RE_0RF---_1RG0LD_0RC0LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6709_02 : ~halts (TM_from_str "1RB0RD_1LC0LE_1RA0LB_0RC0RG_1RF1LB_1LC1RC_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0RE_1LA0RB_0LC0LG_1LF1RB_1RC1LC_1LE---") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6709_03 : ~halts (TM_from_str "1RB0RD_1LC1LB_1RA0LB_0RC1RE_1RF0RG_---1RG_1RB1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1RB_1LA0RB_0LC1LE_1LF0LG_---1LG_1LB1RD") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6709_04 : ~halts (TM_from_str "1RB0RD_1LC1LF_0LD0LB_1RE1RD_1LD0RA_---0LG_1LD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1RF_0RD0RB_1LE1LD_1RD0LA_---0RG_1RD0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6709_05 : ~halts (TM_from_str "1RB0RD_1RC0LF_0LD0RF_0RE0LE_1LD1LA_1LE1RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0RF_0RD0LF_0LE0RE_1RD1RA_1RE1LG_1LA---") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6709_06 : ~halts (TM_from_str "1RB0RE_0LC1RA_1RD1LC_1RF0LE_1RG1LD_---0RA_1LG1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC1LA_1LD1RC_1LF0RE_1LG1RD_---0LA_1RG1LC") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6709_07 : ~halts (TM_from_str "1RB0RE_0RC1RB_0RD1RB_1LE1LG_0LF0LD_1LA0LB_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC1LB_0LD1LB_1RE1RG_0RF0RD_1RA0RB_1LF---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6709_08 : ~halts (TM_from_str "1RB0RE_1LC0LC_0LB0LD_1RE0RC_1RF---_1RG0RF_1RA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RC_0RB0RD_1LE0LC_1LF---_1LG0LF_1LA1LC") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6709_09 : ~halts (TM_from_str "1RB0RE_1LC0LC_1RD0LB_1RA1LD_1RD1RF_0RE1RG_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RC_1LD0RB_1LA1RD_1LD1LF_0LE1LG_1LD---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6709_10 : ~halts (TM_from_str "1RB0RE_1LC0LC_1RD0LB_1RG1LE_0LG0RF_---1RC_0RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RC_1LD0RB_1LG1RE_0RG0LF_---1LC_0LA1RG") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6709_11 : ~halts (TM_from_str "1RB0RE_1LC0LD_0RB0RD_1LE0LC_0RF0LD_1LB1RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RD_0LB0LD_1RE0RC_0LF0RD_1RB1LG_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6709_12 : ~halts (TM_from_str "1RB0RE_1LC0RG_1LE1RD_0LF0RC_0LF1LD_1RA0LD_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LG_1RE1LD_0RF0LC_0RF1RD_1LA0RD_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6709_13 : ~halts (TM_from_str "1RB0RE_1LC0RG_1LE1RD_0LF0RC_0LF1LE_1RA0LD_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LG_1RE1LD_0RF0LC_0RF1RE_1LA0RD_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6709_14 : ~halts (TM_from_str "1RB0RE_1LC1RF_1LD0LB_0LE1RF_1RF1LG_0RA0LC_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LF_1RD0RB_0RE1LF_1LF1RG_0LA0RC_0LF---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6709_15 : ~halts (TM_from_str "1RB0RF_0LC1LE_0RD1LC_1RB1LB_1LF1RE_1RG1RA_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC1RE_0LD1RC_1LB1RB_1RF1LE_1LG1LA_0LA---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6709_16 : ~halts (TM_from_str "1RB0RF_0LC1RE_0LD1LC_0RA0RG_1LF1RE_1RD1RA_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC1LE_0RD1RC_0LA0LG_1RF1LE_1LD1LA_0RA---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6709_17 : ~halts (TM_from_str "1RB0RF_0LC1RE_0RD1LC_0RE1LB_1LF1RE_1RG1RA_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC1LE_0LD1RC_0LE1RB_1RF1LE_1LG1LA_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6709_18 : ~halts (TM_from_str "1RB0RF_0LC1RE_0RD1LC_1RB1LB_0RF1RE_1RG1RA_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC1LE_0LD1RC_1LB1RB_0LF1LE_1LG1LA_0LA---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6709_19 : ~halts (TM_from_str "1RB0RF_0RC---_1RD0RC_1RE1RA_1LF1RC_0LA0LG_1LF0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC---_1LD0LC_1LE1LA_1RF1LC_0RA0RG_1RF0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6709_20 : ~halts (TM_from_str "1RB0RF_0RC1RB_1LD0LD_0LE1RG_1RG1LA_1RD0LB_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC1LB_1RD0RD_0RE1LG_1LG1RA_1LD0RB_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6709_21 : ~halts (TM_from_str "1RB0RF_0RC1RC_1LD1RA_1LE0LG_1RB0LE_0RC1RB_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC1LC_1RD1LA_1RE0RG_1LB0RE_0LC1LB_---0RB") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6709_22 : ~halts (TM_from_str "1RB0RF_1LC0LE_1RA0RD_0LB0LE_1LD1RG_1RE---_0RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RE_1LA0LD_0RB0RE_1RD1LG_1LE---_0LA0LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6709_23 : ~halts (TM_from_str "1RB0RF_1LC1RC_1RD1RB_1LE0LE_0LA0LF_1LD0RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LC_1LD1LB_1RE0RE_0RA0RF_1RD0LG_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6709_24 : ~halts (TM_from_str "1RB0RF_1RC0LD_1RD1RA_1LE0RB_1LA1LD_0RG1RE_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0RD_1LD1LA_1RE0LB_1RA1RD_0LG1LE_---0LE") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
