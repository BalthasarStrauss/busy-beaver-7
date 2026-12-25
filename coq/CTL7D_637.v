(* CTL7D_637.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 637) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_637_00 : ~halts (TM_from_str "1RB0RE_0RC0LF_1LD1RG_1LA1LD_1RA0LC_0LB1LB_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0RF_1RD1LG_1RA1RD_1LA0RC_0RB1RB_1LE---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_637_01 : ~halts (TM_from_str "1RB0RE_0RC0LF_1LD1RG_1LA1LD_1RA0LC_0RD1LB_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0RF_1RD1LG_1RA1RD_1LA0RC_0LD1RB_1LE---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_637_02 : ~halts (TM_from_str "1RB0RE_0RC0LF_1LD1RG_1LA1LD_1RA0LC_0RE1LB_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0RF_1RD1LG_1RA1RD_1LA0RC_0LE1RB_1LE---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_637_03 : ~halts (TM_from_str "1RB0RE_0RC0LF_1LD1RG_1LA1LD_1RA0LC_1LA1LB_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0RF_1RD1LG_1RA1RD_1LA0RC_1RA1RB_1LE---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_637_04 : ~halts (TM_from_str "1RB0RE_0RC0LF_1LD1RG_1LA1LD_1RA0LC_1LB1LB_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0RF_1RD1LG_1RA1RD_1LA0RC_1RB1RB_1LE---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_637_05 : ~halts (TM_from_str "1RB0RE_0RC0LF_1LD1RG_1LA1LD_1RA0LC_1LC1LB_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0RF_1RD1LG_1RA1RD_1LA0RC_1RC1RB_1LE---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_637_06 : ~halts (TM_from_str "1RB0RE_0RC0LF_1LD1RG_1LA1LD_1RA0LC_1LD1LB_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0RF_1RD1LG_1RA1RD_1LA0RC_1RD1RB_1LE---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_637_07 : ~halts (TM_from_str "1RB0RE_0RC0LF_1LD1RG_1LA1LD_1RA0LC_1LE1LB_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0RF_1RD1LG_1RA1RD_1LA0RC_1RE1RB_1LE---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_637_08 : ~halts (TM_from_str "1RB0RE_0RC0LF_1LD1RG_1LA1LD_1RA0LC_1LG1LB_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0RF_1RD1LG_1RA1RD_1LA0RC_1RG1RB_1LE---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_637_09 : ~halts (TM_from_str "1RB0RE_0RC0LF_1LD1RG_1LA1LD_1RA0LC_1RD1LB_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0RF_1RD1LG_1RA1RD_1LA0RC_1LD1RB_1LE---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_637_10 : ~halts (TM_from_str "1RB0RE_0RC0LF_1LD1RG_1LA1LD_1RA0LC_1RF1LB_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0RF_1RD1LG_1RA1RD_1LA0RC_1LF1RB_1LE---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_637_11 : ~halts (TM_from_str "1RB0RE_0RC0LF_1RD1LE_0LE0RA_1RG1LF_1LB0LC_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0RF_1LD1RE_0RE0LA_1LG1RF_1RB0RC_---0LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_637_12 : ~halts (TM_from_str "1RB0RE_0RC0LG_0RD0LE_1LD0LA_1RC0LF_1LB---_0LE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0RG_0LD0RE_1RD0RA_1LC0RF_1RB---_0RE1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_637_13 : ~halts (TM_from_str "1RB0RE_0RC0LG_1LD1RD_0RA---_1RF1RG_1LB1LG_0LF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0RG_1RD1LD_0LA---_1LF1LG_1RB1RG_0RF1LA") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_637_14 : ~halts (TM_from_str "1RB0RE_0RC0LG_1RD0LD_1LC0LE_1LB0RF_1RA---_1LD0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0RG_1LD0RD_1RC0RE_1RB0LF_1LA---_1RD0LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_637_15 : ~halts (TM_from_str "1RB0RE_0RC0RA_0LD0LE_1LE0LG_1RB0LF_1LD1LC_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0LA_0RD0RE_1RE0RG_1LB0RF_1RD1RC_0LF---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_637_16 : ~halts (TM_from_str "1RB0RE_0RC0RA_0LD1LE_1LE0LF_1RA0LD_1LD0RG_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0LA_0RD1RE_1RE0RF_1LA0RD_1RD0LG_1LF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_637_17 : ~halts (TM_from_str "1RB0RE_0RC0RA_0LD1RD_1RE1LB_1LF0LG_0LC1LE_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0LA_0RD1LD_1LE1RB_1RF0RG_0RC1RE_1RA---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_637_18 : ~halts (TM_from_str "1RB0RE_0RC0RA_1LD1LE_1LE0LG_0LF0LD_1LA0RE_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0LA_1RD1RE_1RE0RG_0RF0RD_1RA0LE_0LE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_637_19 : ~halts (TM_from_str "1RB0RE_0RC0RA_1LD1LE_1LE0LG_0LF0LD_1LA0RE_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0LA_1RD1RE_1RE0RG_0RF0RD_1RA0LE_1RA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_637_20 : ~halts (TM_from_str "1RB0RE_0RC0RA_1LD1LE_1LE0LG_0LF0LD_1LA1LA_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0LA_1RD1RE_1RE0RG_0RF0RD_1RA1RA_0LE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_637_21 : ~halts (TM_from_str "1RB0RE_0RC0RA_1LD1LE_1LE0LG_0LF0LD_1RE1LA_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0LA_1RD1RE_1RE0RG_0RF0RD_1LE1RA_0LE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_637_22 : ~halts (TM_from_str "1RB0RE_0RC0RA_1LD1RB_0LE0LD_0RF0LC_1RF1RG_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0LA_1RD1LB_0RE0RD_0LF0RC_1LF1LG_1RE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_637_23 : ~halts (TM_from_str "1RB0RE_0RC0RA_1LD1RF_1LA0LC_0RG1LF_0LD---_1LC0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0LA_1RD1LF_1RA0RC_0LG1RF_0RD---_1RC0LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_637_24 : ~halts (TM_from_str "1RB0RE_0RC0RA_1LD1RF_1LE0LG_0LF0LD_1LA1LA_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0LA_1RD1LF_1RE0RG_0RF0RD_1RA1RA_1LE---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
