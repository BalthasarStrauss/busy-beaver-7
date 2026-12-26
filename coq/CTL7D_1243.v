(* CTL7D_1243.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1243) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1243_00 : ~halts (TM_from_str "1RB1LF_1RC0RA_0RD0RA_1RE0LF_1RF---_0LG0LB_1LB1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LA_0LD0LA_1LE0RF_1LF---_0RG0RB_1RB1RC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1243_01 : ~halts (TM_from_str "1RB1LF_1RC0RA_0RD0RF_1LE---_1LA0LE_0RE0LG_1LF1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LA_0LD0LF_1RE---_1RA0RE_0LE0RG_1RF1RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1243_02 : ~halts (TM_from_str "1RB1LF_1RC0RA_0RD0RF_1RE---_1LA0LE_0RE0LG_1LF1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LA_0LD0LF_1LE---_1RA0RE_0LE0RG_1RF1RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1243_03 : ~halts (TM_from_str "1RB1LF_1RC0RA_0RD1LE_1RE---_1LF1LE_1RB0LG_1LE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LA_0LD1RE_1LE---_1RF1RE_1LB0RG_1RE0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1243_04 : ~halts (TM_from_str "1RB1LF_1RC0RA_0RD1RA_1LE1LA_1LC1LA_0LG0LE_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LA_0LD1LA_1RE1RA_1RC1RA_0RG0RE_---0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1243_05 : ~halts (TM_from_str "1RB1LF_1RC0RA_1LD1RA_1LE0LE_1LB0LD_0LB0LG_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LA_1RD1LA_1RE0RE_1RB0RD_0RB0RG_---1RA") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1243_06 : ~halts (TM_from_str "1RB1LF_1RC0RA_1RD0LE_1RE---_1LA0RE_0LC0LG_0RF0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LA_1LD0RE_1LE---_1RA0LE_0RC0RG_0LF0RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1243_07 : ~halts (TM_from_str "1RB1LF_1RC0RA_1RD0RG_0LE0RD_1LA0LA_1RE0LD_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LA_1LD0LG_0RE0LD_1RA0RA_1LE0RD_0LE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1243_08 : ~halts (TM_from_str "1RB1LF_1RC0RA_1RD0RG_0LE1LA_1LA0LA_1RE0LD_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LA_1LD0LG_0RE1RA_1RA0RA_1LE0RD_0LE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1243_09 : ~halts (TM_from_str "1RB1LF_1RC0RA_1RD1RG_1LE0LE_---0LA_1LE0LG_1RD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LA_1LD1LG_1RE0RE_---0RA_1RE0RG_1LD0LB") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1243_10 : ~halts (TM_from_str "1RB1LF_1RC0RB_0LD1LC_0LA1LE_1RE0RA_0LB0LG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LB_0RD1RC_0RA1RE_1LE0LA_0RB0RG_0LC---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1243_11 : ~halts (TM_from_str "1RB1LF_1RC0RB_0LD1LC_0LA1LE_1RE0RA_0LB0LG_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LB_0RD1RC_0RA1RE_1LE0LA_0RB0RG_1LD---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1243_12 : ~halts (TM_from_str "1RB1LF_1RC0RB_0RD0LC_1LE1RF_1LD1LF_---0LG_1RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LB_0LD0RC_1RE1LF_1RD1RF_---0RG_1LA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1243_13 : ~halts (TM_from_str "1RB1LF_1RC0RB_1LD0LA_0RE0LE_1LC1RB_1LF1LG_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LB_1RD0RA_0LE0RE_1RC1LB_1RF1RG_1RD---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1243_14 : ~halts (TM_from_str "1RB1LF_1RC0RB_1LD0LA_1RD0LE_1LC0RA_1LF1LG_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LB_1RD0RA_1LD0RE_1RC0LA_1RF1RG_1RD---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1243_15 : ~halts (TM_from_str "1RB1LF_1RC0RB_1LD0RA_1RA0LE_0LD0LB_0LA1LG_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LB_1RD0LA_1LA0RE_0RD0RB_0RA1RG_---0LB") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1243_16 : ~halts (TM_from_str "1RB1LF_1RC0RB_1LD0RD_1LA1RE_---0LA_1LD0LG_0LC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LB_1RD0LD_1RA1LE_---0RA_1RD0RG_0RC0RD") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1243_17 : ~halts (TM_from_str "1RB1LF_1RC0RB_1LD1RB_1LE0LD_1LA1RG_0LE0LA_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LB_1RD1LB_1RE0RD_1RA1LG_0RE0RA_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1243_18 : ~halts (TM_from_str "1RB1LF_1RC0RB_1LD1RD_1RG0LE_---1LF_1LD0LA_1RF1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LB_1RD1LD_1LG0RE_---1RF_1RD0RA_1LF1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1243_19 : ~halts (TM_from_str "1RB1LF_1RC0RB_1LD1RD_1RG1LE_---1RF_1LD0LA_1RF1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LB_1RD1LD_1LG1RE_---1LF_1RD0RA_1LF1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1243_20 : ~halts (TM_from_str "1RB1LF_1RC0RB_1LD1RE_---1LC_1RG0LA_1LE0LA_1RF1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LB_1RD1LE_---1RC_1LG0RA_1RE0RA_1LF1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1243_21 : ~halts (TM_from_str "1RB1LF_1RC0RB_1LD1RE_1RD0LC_1RA1LG_---0LE_1LA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LB_1RD1LE_1LD0RC_1LA1RG_---0RE_1RA0LD") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1243_22 : ~halts (TM_from_str "1RB1LF_1RC0RB_1RD1RB_1LE0LG_0RC0LF_1LD0LA_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LB_1LD1LB_1RE0RG_0LC0RF_1RD0RA_---0LF") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1243_23 : ~halts (TM_from_str "1RB1LF_1RC0RC_0RD1RB_1LE0LG_0LA0LC_---1LD_0LA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LC_0LD1LB_1RE0RG_0RA0RC_---1RD_0RA0LC") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1243_24 : ~halts (TM_from_str "1RB1LF_1RC0RC_1LD0RA_1RD1LE_1LG0LA_0RE0LD_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LC_1RD0LA_1LD1RE_1RG0RA_0LE0RD_---0RB") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
