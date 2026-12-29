(* CTL7D_6696.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6696) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6696_00 : ~halts (TM_from_str "1RB0RF_1LC---_1LE1LD_1LC1LG_1RA0LC_0RE0LF_1LG1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC---_1RE1RD_1RC1RG_1LA0RC_0LE0RF_1RG1LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6696_01 : ~halts (TM_from_str "1RB0RF_1LC0RG_1RF0LD_0RE0LA_1LB---_0LD1RA_1LE1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LG_1LF0RD_0LE0RA_1RB---_0RD1LA_1RE1LD") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6696_02 : ~halts (TM_from_str "1RB0RF_1LC1RE_1LD1LC_0RB0LC_1LF1RE_1RG1RA_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LE_1RD1RC_0LB0RC_1RF1LE_1LG1LA_0LA---") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6696_03 : ~halts (TM_from_str "1RB0RF_1RC---_1LC0LD_1LE0LD_1RA1LG_1RE1LF_1LF0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC---_1RC0RD_1RE0RD_1LA1RG_1LE1RF_1RF0LD") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6696_04 : ~halts (TM_from_str "1RB0RG_0RC1RA_0RD1RA_1LE---_1RF1LA_0LE1LF_0RF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1LA_0LD1LA_1RE---_1LF1RA_0RE1RF_0LF0RD") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6696_05 : ~halts (TM_from_str "1RB0RG_1LC0LB_1RA1LD_0LE1RB_1RF0LB_0RA---_1RF1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0RB_1LA1RD_0RE1LB_1LF0RB_0LA---_1LF1LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6696_06 : ~halts (TM_from_str "1RB0RG_1LC1LF_0RE0RD_0RA0LE_0LF1RC_1LD1LE_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1RF_0LE0LD_0LA0RE_0RF1LC_1RD1RE_1LE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 3)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6696_07 : ~halts (TM_from_str "1RB0RG_1LC1RC_0LD0RB_1RE0LC_1RF0RA_1LB0RD_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LC_0RD0LB_1LE0RC_1LF0LA_1RB0LD_0RB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6696_08 : ~halts (TM_from_str "1RB0RG_1LC1RD_---0LD_0LE0RF_1LA1LE_0RA1RF_0RC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LD_---0RD_0RE0LF_1RA1RE_0LA1LF_0LC0RE") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6696_09 : ~halts (TM_from_str "1RB0RG_1LC1RD_1RE1LD_1LC0LC_1LE1LF_---1RG_0RB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LD_1LE1RD_1RC0RC_1RE1RF_---1LG_0LB1LA") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6696_11 : ~halts (TM_from_str "1RB0RG_1RC1LF_1RD0RA_1LE0LE_1LB0LE_1LA0RD_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1RF_1LD0LA_1RE0RE_1RB0RE_1RA0LD_---1RF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6696_12 : ~halts (TM_from_str "1RB0RG_1RC1RF_1LD0LC_0LE1LC_1RA1LA_0RE0LE_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LF_1RD0RC_0RE1RC_1LA1RA_0LE0RE_---1LF") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6696_13 : ~halts (TM_from_str "1RB1LA_0RC1LC_1LD0RE_0LA0LF_1RC1RE_0LG0LD_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1RC_1RD0LE_0RA0RF_1LC1LE_0RG0RD_---1LB") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6696_14 : ~halts (TM_from_str "1RB1LA_1RC1LG_1RD0RA_1RE---_1LF0LF_1LB0LF_1LA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1RG_1LD0LA_1LE---_1RF0RF_1RB0RF_1RA0LE") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6696_15 : ~halts (TM_from_str "1RB1LC_1LC0LC_1RD1LB_0LD1LE_---1RF_1RA0RG_0LF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0RC_1LD1RB_0RD1RE_---1LF_1LA0LG_0RF0LA") (CPS_LRU_FAR 20000 10000 2 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6696_16 : ~halts (TM_from_str "1RB1LC_1RC0LD_1LB0RE_1LF1RE_0RD0RB_1LE0LG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0RD_1RB0LE_1RF1LE_0LD0LB_1RE0RG_0RA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6696_17 : ~halts (TM_from_str "1RB1LD_0RC1RF_1LD1RB_1LE1RE_0LA0RD_0RG1LA_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LF_1RD1LB_1RE1LE_0RA0LD_0LG1RA_---0LC") (RWL_mod_FAR 20000 10000 2 3200 2 3 3 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6696_18 : ~halts (TM_from_str "1RB1LD_1RC0RG_1LA0LA_1RF0LE_1RC1LE_---0RA_1RF1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LG_1RA0RA_1LF0RE_1LC1RE_---0LA_1LF1RA") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6696_19 : ~halts (TM_from_str "1RB1LE_0RC1RF_1RD1RB_0LA0RE_1LD1RD_0RG1LA_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LF_1LD1LB_0RA0LE_1RD1LD_0LG1RA_---0LC") (RWL_mod_FAR 20000 10000 2 3200 2 3 3 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6696_20 : ~halts (TM_from_str "1RB1LE_1LC---_0RF1RD_0RG0LA_1LC0LE_0LA1RC_1LE0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC---_0LF1LD_0LG0RA_1RC0RE_0RA1LC_1RE0LB") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6696_21 : ~halts (TM_from_str "1RB1LE_1LC0LC_0LD1LB_0RE1RG_1RF0RG_---1RA_1RE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0RC_0RD1RB_0LE1LG_1LF0LG_---1LA_1LE0LA") (CPS_LRU_FAR 20000 10000 2 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6696_22 : ~halts (TM_from_str "1RB1LE_1LC0LC_1RD1LB_0LE0RA_1LF0RD_0RF1RG_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0RC_1LD1RB_0RE0LA_1RF0LD_0LF1LG_---1LA") (CPS_LRU_FAR 20000 10000 2 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6696_23 : ~halts (TM_from_str "1RB1LE_1LC0LF_1RB1RD_0RF0LA_1LC0LB_1LB0RG_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0RF_1LB1LD_0LF0RA_1RC0RB_1RB0LG_1LC---") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6696_24 : ~halts (TM_from_str "1RB1LE_1RC1RB_1LD0RG_1LA0LE_1LC0RF_0RD---_1RB1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LB_1RD0LG_1RA0RE_1RC0LF_0LD---_1LB1LC") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
