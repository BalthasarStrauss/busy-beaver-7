(* CTL7D_548.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 548) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_548_00 : ~halts (TM_from_str "1RB0LE_1RC0LF_1RD0RB_0LA0RA_1LA1RD_1LB0RG_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0RF_1LD0LB_0RA0LA_1RA1LD_1RB0LG_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_548_01 : ~halts (TM_from_str "1RB0LE_1RC0LG_0LD0RE_1LB1LD_0LF1LB_0RA---_1LA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0RG_0RD0LE_1RB1RD_0RF1RB_0LA---_1RA0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_548_02 : ~halts (TM_from_str "1RB0LE_1RC0RA_0RD0RF_1LE0LE_1LA0LD_1RG---_1LE0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LA_0LD0LF_1RE0RE_1RA0RD_1LG---_1RE0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_548_03 : ~halts (TM_from_str "1RB0LE_1RC0RA_1LD1RG_1RF1LE_1LD1LA_---1RG_1RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LA_1RD1LG_1LF1RE_1RD1RA_---1LG_1LA1LF") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_548_04 : ~halts (TM_from_str "1RB0LE_1RC0RA_1RD0RA_1LA1RF_1LA0LA_1RG---_1RB0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LA_1LD0LA_1RA1LF_1RA0RA_1LG---_1LB0LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_548_05 : ~halts (TM_from_str "1RB0LE_1RC0RA_1RD0RG_1LA1RB_0RF0LA_0LD0LD_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LA_1LD0LG_1RA1LB_0LF0RA_0RD0RD_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_548_06 : ~halts (TM_from_str "1RB0LE_1RC0RB_1LD1RG_0LE0LD_1RF0LA_0RA0RD_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LB_1RD1LG_0RE0RD_1LF0RA_0LA0LD_0LE---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_548_07 : ~halts (TM_from_str "1RB0LE_1RC0RC_0LD1RA_0LG1LE_1LF1LF_1LA0LD_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LC_0RD1LA_0RG1RE_1RF1RF_1RA0RD_---1RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_548_08 : ~halts (TM_from_str "1RB0LE_1RC0RC_1RD1LA_1RE1RE_1LF0LB_---1LG_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LC_1LD1RA_1LE1LE_1RF0RB_---1RG_1RA1RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_548_09 : ~halts (TM_from_str "1RB0LE_1RC0RD_1RD0RB_1LA1LB_0LA0LF_1LG1LB_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LD_1LD0LB_1RA1RB_0RA0RF_1RG1RB_---0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_548_10 : ~halts (TM_from_str "1RB0LE_1RC0RF_1LD---_1RD1LA_1LA0LA_1RB0RG_1LC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LF_1RD---_1LD1RA_1RA0RA_1LB0LG_1RC0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_548_11 : ~halts (TM_from_str "1RB0LE_1RC0RF_1RD1RC_1LA0RD_1LA0LA_1RB1RG_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LF_1LD1LC_1RA0LD_1RA0RA_1LB1LG_1LE---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_548_12 : ~halts (TM_from_str "1RB0LE_1RC0RG_1RD0LA_1LA0RF_0LA1LA_0RG---_1RB1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LG_1LD0RA_1RA0LF_0RA1RA_0LG---_1LB1LC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_548_13 : ~halts (TM_from_str "1RB0LE_1RC1LF_1LD0RG_---0LA_1LA0LF_0LD1RC_1RB0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1RF_1RD0LG_---0RA_1RA0RF_0RD1LC_1LB0LB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_548_14 : ~halts (TM_from_str "1RB0LE_1RC1LG_0LD0RF_1LB1LA_1LC---_0RB1RG_1LD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1RG_0RD0LF_1RB1RA_1RC---_0LB1LG_1RD0RC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_548_15 : ~halts (TM_from_str "1RB0LE_1RC1RB_1RD0LF_1RE0RC_1LF1RG_1LC0LC_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LB_1LD0RF_1LE0LC_1RF1LG_1RC0RC_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_548_16 : ~halts (TM_from_str "1RB0LE_1RC1RF_1RD1LE_1LA0RA_0RD0LA_0RB1RG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LF_1LD1RE_1RA0LA_0LD0RA_0LB1LG_0RE---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_548_17 : ~halts (TM_from_str "1RB0LF_0LC---_1LD0RC_1RE1LD_0RG1LA_1RE0LE_1LC1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC---_1RD0LC_1LE1RD_0LG1RA_1LE0RE_1RC1LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_548_18 : ~halts (TM_from_str "1RB0LF_0LC0LD_0RD0RB_1RE1LG_1LF0RC_1LD0LE_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0RD_0LD0LB_1LE1RG_1RF0LC_1RD0RE_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_548_19 : ~halts (TM_from_str "1RB0LF_0LC0RD_---1LA_1RE1LG_1RA0RA_0LD1LG_0LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0LD_---1RA_1LE1RG_1LA0LA_0RD1RG_0RA0RB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_548_20 : ~halts (TM_from_str "1RB0LF_0RC0LB_1RD0LG_1RE0RG_1LA0RA_0LA0LE_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0RB_1LD0RG_1LE0LG_1RA0LA_0RA0RE_1LB---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_548_21 : ~halts (TM_from_str "1RB0LF_0RC0RA_0RD0RF_1RE---_1RF0LA_1LA0LG_0LE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LA_0LD0LF_1LE---_1LF0RA_1RA0RG_0RE1LG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_548_22 : ~halts (TM_from_str "1RB0LF_0RC0RE_1LD0LC_1LE1LG_0RA0LD_1RE---_0RC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LE_1RD0RC_1RE1RG_0LA0RD_1LE---_0LC0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_548_23 : ~halts (TM_from_str "1RB0LF_0RC0RG_0LC1RD_0RE0RG_1LF---_1LA0LA_1RB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LG_0RC1LD_0LE0LG_1RF---_1RA0RA_1LB0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_548_24 : ~halts (TM_from_str "1RB0LF_0RC0RG_0RD0RE_1LD0LA_0RD1RD_1LA---_1LG1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LG_0LD0LE_1RD0RA_0LD1LD_1RA---_1RG1RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
