(* CTL7D_6666.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6666) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6666_00 : ~halts (TM_from_str "1RB0LF_0RC0LC_1RD0LA_1LB0RE_---0LA_0RD1LG_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0RC_1LD0RA_1RB0LE_---0RA_0LD1RG_1RA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6666_01 : ~halts (TM_from_str "1RB0LF_1LC0RD_0RE0LD_1LA0RB_---0LA_1LG0LF_1RD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LD_0LE0RD_1RA0LB_---0RA_1RG0RF_1LD0RC") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6666_02 : ~halts (TM_from_str "1RB0LF_1LC0RD_1RD0LC_1LE0RB_0LB0RF_---0LG_1LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LD_1LD0RC_1RE0LB_0RB0LF_---0RG_1RA0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6666_03 : ~halts (TM_from_str "1RB0LF_1LC1RD_---0RD_0RG1RE_1LF0LF_0RB0LE_1RA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LD_---0LD_0LG1LE_1RF0RF_0LB0RE_1LA0LG") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6666_04 : ~halts (TM_from_str "1RB0LF_1RC0RB_1RD0RE_1RE1RG_1LA0LA_1LF1LA_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LB_1LD0LE_1LE1LG_1RA0RA_1RF1RA_1LA---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6666_05 : ~halts (TM_from_str "1RB0LF_1RC0RD_0LD1RA_1RG1LE_---0LF_0LD1LC_0RC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LD_0RD1LA_1LG1RE_---0RF_0RD1RC_0LC0RA") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6666_06 : ~halts (TM_from_str "1RB0LF_1RC0RF_1LD1RB_1LA1LE_0LG0RF_0RB0LD_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LF_1RD1LB_1RA1RE_0RG0LF_0LB0RD_1RE---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6666_07 : ~halts (TM_from_str "1RB0LF_1RC0RG_1LC1RD_---0LE_1LF0LF_1LA1LF_0RE1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LG_1RC1LD_---0RE_1RF0RF_1RA1RF_0LE1LB") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6666_08 : ~halts (TM_from_str "1RB0LF_1RC1RB_1RD0RB_1RE1LD_1LA0LG_---0LD_1RC1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LB_1LD0LB_1LE1RD_1RA0RG_---0RD_1LC1RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6666_09 : ~halts (TM_from_str "1RB0LG_0LB1RC_1RD1RF_0RE0RA_1LF1RG_0LA---_0LC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RB1LC_1LD1LF_0LE0LA_1RF1LG_0RA---_0RC0LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6666_10 : ~halts (TM_from_str "1RB0LG_0LC---_1LF0RD_1LE0RC_0LC0LA_1RD0LF_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC---_1RF0LD_1RE0LC_0RC0RA_1LD0RF_---1LE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6666_11 : ~halts (TM_from_str "1RB0LG_0RC0RD_1RD1LA_1RE0RA_1LF1RD_1LC1LF_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LD_1LD1RA_1LE0LA_1RF1LD_1RC1RF_1RE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6666_12 : ~halts (TM_from_str "1RB0LG_1LC1LE_1LA0RD_1LF0RC_---0LD_1RC0LF_1RA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1RE_1RA0LD_1RF0LC_---0RD_1LC0RF_1LA1RE") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6666_13 : ~halts (TM_from_str "1RB0RA_0LC0RF_1LG1LD_0LE0LE_1LF0LA_1RA1LB_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0LF_1RG1RD_0RE0RE_1RF0RA_1LA1RB_---1RB") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6666_14 : ~halts (TM_from_str "1RB0RB_0LC0LE_1RG1LD_1LA0LD_1LD0RF_1RA---_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0RC0RE_1LG1RD_1RA0RD_1RD0LF_1LA---_0LE---") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6666_15 : ~halts (TM_from_str "1RB0RB_0LC0RF_1LE1LD_1LC0RG_1RA0LA_0LF1RA_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0RC0LF_1RE1RD_1RC0LG_1LA0RA_0RF1LA_---1LD") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6666_16 : ~halts (TM_from_str "1RB0RB_1RC0RE_1LD---_1LE0LE_0RG1RF_1LF1LD_0LD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC0LE_1RD---_1RE0RE_0LG1LF_1RF1RD_0RD1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6666_17 : ~halts (TM_from_str "1RB0RB_1RC1LF_1LD0RE_1RG0LA_1LA0RD_0LB0LC_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC1RF_1RD0LE_1LG0RA_1RA0LD_0RB0RC_---1RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6666_18 : ~halts (TM_from_str "1RB0RC_0RC0LC_1RD1RA_1RE0LF_1RF---_1LG1LF_0RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC0RC_1LD1LA_1LE0RF_1LF---_1RG1RF_0LA1LD") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6666_19 : ~halts (TM_from_str "1RB0RC_0RC0LF_0RD0RG_0LE1RC_1LF0LF_0RD1LD_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC0RF_0LD0LG_0RE1LC_1RF0RF_0LD1RD_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6666_20 : ~halts (TM_from_str "1RB0RD_0RC0RA_1RD0RE_1LE0LB_0LG0LF_0RD---_0LA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC0LA_1LD0LE_1RE0RB_0RG0RF_0LD---_0RA1RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6666_21 : ~halts (TM_from_str "1RB0RD_1LC0LE_0RF0RD_0LB0LE_1LD1RG_1RE0RF_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0RE_0LF0LD_0RB0RE_1RD1LG_1LE0LF_0LA---") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6666_22 : ~halts (TM_from_str "1RB0RD_1LC1LF_1RA1LD_1RE0LB_1RC0RF_0RG1RC_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1RF_1LA1RD_1LE0RB_1LC0LF_0LG1LC_---0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6666_23 : ~halts (TM_from_str "1RB0RD_1LC1RE_0LD0LB_1LA0LB_0RF0RG_1RD0RG_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LE_0RD0RB_1RA0RB_0LF0LG_1LD0LG_1LB---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6666_24 : ~halts (TM_from_str "1RB0RE_0LC0LF_1LE1LD_0LB0LG_1RF---_1LB1RG_0RA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC0RF_1RE1RD_0RB0RG_1LF---_1RB1LG_0LA1RD") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
