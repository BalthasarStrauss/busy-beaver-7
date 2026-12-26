(* CTL7D_1283.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1283) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1283_00 : ~halts (TM_from_str "1RB1LG_0RC1LF_1RD1LA_0RE0LB_1LB0RF_0LC1LF_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1RF_1LD1RA_0LE0RB_1RB0LF_0RC1RF_---0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1283_01 : ~halts (TM_from_str "1RB1LG_0RC1LF_1RD1LA_1RE0RD_1LE0LC_1LG1LA_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1RF_1LD1RA_1LE0LD_1RE0RC_1RG1RA_0RB---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1283_02 : ~halts (TM_from_str "1RB1LG_0RC1LF_1RD1LA_1RE0RD_1LE0LC_1RC1LA_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1RF_1LD1RA_1LE0LD_1RE0RC_1LC1RA_0RB---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1283_03 : ~halts (TM_from_str "1RB1LG_0RC1LF_1RD1LA_1RE0RD_1LE0LC_1RF1LA_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1RF_1LD1RA_1LE0LD_1RE0RC_1LF1RA_0RB---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1283_04 : ~halts (TM_from_str "1RB1LG_0RC1LF_1RD1LE_1RE0RD_0LB0LE_1LG1LA_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1RF_1LD1RE_1LE0LD_0RB0RE_1RG1RA_0LC---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1283_05 : ~halts (TM_from_str "1RB1LG_0RC1LF_1RD1LE_1RE0RD_0LB0LE_1RF1LA_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1RF_1LD1RE_1LE0LD_0RB0RE_1LF1RA_0LC---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1283_06 : ~halts (TM_from_str "1RB1LG_0RC1LG_0RD1LA_1RE---_1RF0RE_0LC0LB_1RC1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1RG_0LD1RA_1LE---_1LF0LE_0RC0RB_1LC1RF") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1283_07 : ~halts (TM_from_str "1RB1LG_0RC1LG_1RD0LF_0RE0LG_1LF---_1LC0LC_1RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1RG_1LD0RF_0LE0RG_1RF---_1RC0RC_1LA1LG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1283_08 : ~halts (TM_from_str "1RB1LG_0RC1RA_1LC1RD_1LE0LE_1RF0LD_0RA0RD_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1LA_1RC1LD_1RE0RE_1LF0RD_0LA0LD_---0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1283_09 : ~halts (TM_from_str "1RB1LG_0RC1RA_1LD1RA_1LE0LA_1LB0RF_0LE1LD_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1LA_1RD1LA_1RE0RA_1RB0LF_0RE1RD_---0RF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1283_10 : ~halts (TM_from_str "1RB1LG_0RC1RA_1RD1LE_1RE0RB_1LC1RF_0RA0LC_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1LA_1LD1RE_1LE0LB_1RC1LF_0LA0RC_---1LD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1283_11 : ~halts (TM_from_str "1RB1LG_0RC1RB_0RD0RA_0RE0RC_0LF---_1LF0LA_0LF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1LB_0LD0LA_0LE0LC_0RF---_1RF0RA_0RF0RD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1283_12 : ~halts (TM_from_str "1RB1LG_0RC1RB_0RD0RA_1LE0RC_1LF---_1LF0LA_0LF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1LB_0LD0LA_1RE0LC_1RF---_1RF0RA_0RF0RD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1283_13 : ~halts (TM_from_str "1RB1LG_0RC1RB_0RD1RB_1LE0LE_0LE0LF_1LA1RD_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1LB_0LD1LB_1RE0RE_0RE0RF_1RA1LD_---1RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1283_14 : ~halts (TM_from_str "1RB1LG_0RC1RB_1LD0RA_0LE0LC_1LF1LD_1LA0LD_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1LB_1RD0LA_0RE0RC_1RF1RD_1RA0RD_0LE---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1283_15 : ~halts (TM_from_str "1RB1LG_0RC1RB_1LD0RD_0LE0LA_0LF1LE_0RA0LD_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1LB_1RD0LD_0RE0RA_0RF1RE_0LA0RD_---0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1283_16 : ~halts (TM_from_str "1RB1LG_0RC1RB_1LD0RF_1LE0LE_0LA1LD_0RD1RB_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1LB_1RD0LF_1RE0RE_0RA1RD_0LD1LB_1RE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1283_17 : ~halts (TM_from_str "1RB1LG_0RC1RB_1LD1RB_0LE0LA_---1RF_1LA1LF_0LF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1LB_1RD1LB_0RE0RA_---1LF_1RA1RF_0RF0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1283_18 : ~halts (TM_from_str "1RB1LG_0RC1RB_1LD1RF_1RD1LE_0LA0LD_1LA0RF_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1LB_1RD1LF_1LD1RE_0RA0RD_1RA0LF_1RD---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1283_19 : ~halts (TM_from_str "1RB1LG_0RC1RB_1RD1RA_1LE0RF_0LA0LD_0LE---_1RG0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1LB_1LD1LA_1RE0LF_0RA0RD_0RE---_1LG0LE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1283_20 : ~halts (TM_from_str "1RB1LG_0RC1RB_1RD1RF_1LE0LE_0LA1LD_1LB0RC_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1LB_1LD1LF_1RE0RE_0RA1RD_1RB0LC_1RF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1283_21 : ~halts (TM_from_str "1RB1LG_0RC1RC_0RD0RE_1RE0RG_1RF1LA_0LE---_1LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1LC_0LD0LE_1LE0LG_1LF1RA_0RE---_1RA0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1283_22 : ~halts (TM_from_str "1RB1LG_0RC1RC_1LD0RB_0LE0LC_1LE1LF_0RA0LA_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1LC_1RD0LB_0RE0RC_1RE1RF_0LA0RA_1LE---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1283_23 : ~halts (TM_from_str "1RB1LG_0RC1RC_1LD0RB_1LE0LF_1LF0LC_0LA0LC_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1LC_1RD0LB_1RE0RF_1RF0RC_0RA0RC_1LD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1283_24 : ~halts (TM_from_str "1RB1LG_0RC1RC_1LD1RA_1RE1LF_---1LD_1LA0LB_0LD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1LC_1RD1LA_1LE1RF_---1RD_1RA0RB_0RD0LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
