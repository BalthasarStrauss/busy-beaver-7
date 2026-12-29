(* CTL7D_6649.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6649) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6649_00 : ~halts (TM_from_str "1RB0RE_1LC1RF_1LD0LB_0LE1RF_1RF0LG_0RA0LC_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LF_1RD0RB_0RE1LF_1LF0RG_0LA0RC_1RD---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6649_01 : ~halts (TM_from_str "1RB0RE_1RC0LG_0RD1LE_1LB---_1LF1RA_1LB1LA_0RE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0RG_0LD1RE_1RB---_1RF1LA_1RB1RA_0LE0RC") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6649_02 : ~halts (TM_from_str "1RB0RF_0LC1LE_0LD1LC_0RA1RB_0RF1RE_1RG1RA_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC1RE_0RD1RC_0LA1LB_0LF1LE_1LG1LA_0LC---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6649_03 : ~halts (TM_from_str "1RB0RF_0LC1LE_0RA1LD_0LC1LD_0RF1RE_1RG1RA_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC1RE_0LA1RD_0RC1RD_0LF1LE_1LG1LA_0LB---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6649_04 : ~halts (TM_from_str "1RB0RF_0RC0LE_1RD0LA_0LE1RA_0LB1LE_1RG0RB_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0RE_1LD0RA_0RE1LA_0RB1RE_1LG0LB_1LF---") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6649_05 : ~halts (TM_from_str "1RB0RF_1LB1RC_1RD1RC_1LE0LE_1LA0LF_1LD0RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RB1LC_1LD1LC_1RE0RE_1RA0RF_1RD0LG_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6649_06 : ~halts (TM_from_str "1RB0RF_1LC1RA_---1LD_1RC0RE_1LG1LF_0LE1RG_0RB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LA_---1RD_1LC0LE_1RG1RF_0RE1LG_0LB0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6649_07 : ~halts (TM_from_str "1RB0RF_1LC1RB_1LD0LB_1RE---_1RA0LA_1RG1LE_0RD1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LB_1RD0RB_1LE---_1LA0RA_1LG1RE_0LD1LE") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6649_08 : ~halts (TM_from_str "1RB0RG_0LC0LA_1LF1RD_0RE---_0RB0RF_1LA0LC_1RC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC0RA_1RF1LD_0LE---_0LB0LF_1RA0RC_1LC0RB") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6649_09 : ~halts (TM_from_str "1RB0RG_0RC1RB_0RD1RB_1LE0LA_0LF0LD_1LA0LB_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1LB_0LD1LB_1RE0RA_0RF0RD_1RA0RB_---0RD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6649_10 : ~halts (TM_from_str "1RB0RG_1LC---_1RF1LD_0LE1LG_0RC1LE_1LA1RF_1LC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC---_1LF1RD_0RE1RG_0LC1RE_1RA1LF_1RC1LA") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6649_11 : ~halts (TM_from_str "1RB0RG_1LC1RC_0LD0RB_1RE0LC_1RF0RA_0RB0RD_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LC_0RD0LB_1LE0RC_1LF0LA_0LB0LD_0RB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6649_12 : ~halts (TM_from_str "1RB0RG_1RC0LG_1LD1RE_1RG0LC_1LF0LE_---1LD_1RE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RG_1RD1LE_1LG0RC_1RF0RE_---1RD_1LE1LA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6649_13 : ~halts (TM_from_str "1RB0RG_1RC1LF_1RD0RA_1LE0LE_1LB0LE_1LA0RE_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1RF_1LD0LA_1RE0RE_1RB0RE_1RA0LE_---1RF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6649_14 : ~halts (TM_from_str "1RB1LB_0LC0RF_1LA1LD_0LE0LG_1LC---_1RC0RA_1RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RC0LF_1RA1RD_0RE0RG_1RC---_1LC0LA_1LA0RC") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6649_15 : ~halts (TM_from_str "1RB1LB_1LC0LE_1RE1RD_0RF0LA_1LC0LF_1LB0RG_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0RE_1LE1LD_0LF0RA_1RC0RF_1RB0LG_1LC---") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6649_16 : ~halts (TM_from_str "1RB1LC_0LA0RG_0LD0RD_0RE0LF_1RF1RD_1LA1RE_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA0LG_0RD0LD_0LE0RF_1LF1LD_1RA1LE_0LA---") (RWL_mod_FAR 40000 20000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6649_17 : ~halts (TM_from_str "1RB1LC_1LA1RE_1LD1LD_1RE0LF_1LB1RF_0LG0RE_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LE_1RD1RD_1LE0RF_1RB1LF_0RG0LE_---1RA") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6649_18 : ~halts (TM_from_str "1RB1LC_1LC0LC_1RD1LB_1LF0RE_1RF0RA_1RB0LG_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0RC_1LD1RB_1RF0LE_1LF0LA_1LB0RG_---1LE") (CPS_LRU_FAR 20000 10000 2 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6649_19 : ~halts (TM_from_str "1RB1LD_1LC0RG_1RD0LC_0RE0RB_0LB1RF_1RA---_1RF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LG_1LD0RC_0LE0LB_0RB1LF_1LA---_1LF0RB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6649_20 : ~halts (TM_from_str "1RB1LE_0RC0RG_1LD0RF_1LA1RC_0LA0LE_1RB1RD_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LG_1RD0LF_1RA1LC_0RA0RE_1LB1LD_---0RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6649_21 : ~halts (TM_from_str "1RB1LE_1LC---_1RA1RD_0RG0LE_1RE1LF_1LD0LA_1RC0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC---_1LA1LD_0LG0RE_1LE1RF_1RD0RA_1LC0LC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6649_22 : ~halts (TM_from_str "1RB1LE_1LC0LG_1RD1LB_0LC1RA_1RD0RF_---0RA_1LF1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0RG_1LD1RB_0RC1LA_1LD0LF_---0LA_1RF1LD") (CPS_LRU_FAR 20000 10000 2 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6649_23 : ~halts (TM_from_str "1RB1LE_1RC1RB_1LD1RG_---0LE_0LA0LF_1RE0LC_0RB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LB_1RD1LG_---0RE_0RA0RF_1LE0RC_0LB0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6649_24 : ~halts (TM_from_str "1RB1LF_0RC0LA_1LD0RG_1LE0LC_1RD1RB_1LE0LF_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0RA_1RD0LG_1RE0RC_1LD1LB_1RE0RF_1LE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
