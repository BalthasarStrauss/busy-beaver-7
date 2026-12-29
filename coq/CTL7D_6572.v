(* CTL7D_6572.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6572) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6572_00 : ~halts (TM_from_str "1RB0RG_1RC0RG_1LD1RD_0RF0LE_0LD1LD_0LA1RB_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LG_1RD1LD_0LF0RE_0RD1RD_0RA1LB_1LF---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6572_01 : ~halts (TM_from_str "1RB1LA_0RC0LG_1LD0RG_1RE0RC_0RF1RD_1RG---_1LG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0RG_1RD0LG_1LE0LC_0LF1LD_1LG---_1RG0RA") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6572_02 : ~halts (TM_from_str "1RB1LA_0RC0RD_1RD0RE_1RE0RF_0LF0LE_1RA1RG_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0LD_1LD0LE_1LE0LF_0RF0RE_1LA1LG_1RE---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6572_03 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0LD_1LE0LC_0LF1RE_0RA1RG_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LB_1RD0RD_1RE0RC_0RF1LE_0LA1LG_0LF---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6572_04 : ~halts (TM_from_str "1RB1LA_1RC0RE_1LD0LD_1RA0LC_1RA1RF_0RE1RG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LE_1RD0RD_1LA0RC_1LA1LF_0LE1LG_0RA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6572_05 : ~halts (TM_from_str "1RB1LB_0LC0LF_1LE0RD_1LB0RC_1RD0LE_1RB1LG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RC0RF_1RE0LD_1RB0LC_1LD0RE_1LB1RG_---0LA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6572_06 : ~halts (TM_from_str "1RB1LB_0LC1LD_0RA1LC_0RE1RD_1RF1RG_0RB---_1RB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RC1RD_0LA1RC_0LE1LD_1LF1LG_0LB---_1LB0LE") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6572_07 : ~halts (TM_from_str "1RB1LB_1LC0LB_0RE1RD_0RF0LA_1LE1RC_1LB0RG_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0RB_0LE1LD_0LF0RA_1RE1LC_1RB0LG_1RC---") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6572_08 : ~halts (TM_from_str "1RB1LC_0LA1RD_1LD0LG_0RB1RE_0RF0LA_1LB0RG_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1LD_1RD0RG_0LB1LE_0LF0RA_1RB0LG_1RD---") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6572_09 : ~halts (TM_from_str "1RB1LC_1LC---_---0LD_1LE0RF_1RF0LE_1LG0RD_0LD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC---_---0RD_1RE0LF_1LF0RE_1RG0LD_0RD0RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6572_10 : ~halts (TM_from_str "1RB1LC_1RC0RB_0LD0RA_1LG1LE_0LF1RF_1LA0LB_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0LB_0RD0LA_1RG1RE_0RF1LF_1RA0RB_---1RC") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6572_11 : ~halts (TM_from_str "1RB1LC_1RC1RD_0LA1LA_1LF1RE_1LA0RD_1RF0RG_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1LD_0RA1RA_1RF1LE_1RA0LD_1LF0LG_---1LB") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6572_12 : ~halts (TM_from_str "1RB1LD_1RC0LD_1RD1RE_1LA1LB_1RF1LG_1RG0LG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RD_1LD1LE_1RA1RB_1LF1RG_1LG0RG_---0LA") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6572_13 : ~halts (TM_from_str "1RB1LE_0RC1LG_1LD0RD_0RA0LF_0LD---_1LC1LA_0RD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1RG_1RD0LD_0LA0RF_0RD---_1RC1RA_0LD1LG") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6572_14 : ~halts (TM_from_str "1RB1LE_0RC1RD_1LC1RB_0RG0LA_1LB0LF_1LB---_1LF0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LD_1RC1LB_0LG0RA_1RB0RF_1RB---_1RF0LF") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6572_15 : ~halts (TM_from_str "1RB1LE_1LC0LF_1RB1RD_0RF0LA_1LC0LB_1LE0RG_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0RF_1LB1LD_0LF0RA_1RC0RB_1RE0LG_1LC---") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6572_16 : ~halts (TM_from_str "1RB1LE_1LC0LF_1RB1RD_0RF0LA_1LC0LE_1LB0RG_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0RF_1LB1LD_0LF0RA_1RC0RE_1RB0LG_1LC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6572_17 : ~halts (TM_from_str "1RB1LE_1RC---_1RD0RE_0LA0LF_1RF0LF_1LE0LG_1LE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC---_1LD0LE_0RA0RF_1LF0RF_1RE0RG_1RE0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6572_18 : ~halts (TM_from_str "1RB1LF_0LC0LA_1LE0RD_1LB0RC_1RD0LE_---0LG_0RG0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC0RA_1RE0LD_1RB0LC_1LD0RE_---0RG_0LG0RD") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6572_19 : ~halts (TM_from_str "1RB1LF_0LC0LA_1LE0RD_1LB0RC_1RD0LE_0LG0RF_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC0RA_1RE0LD_1RB0LC_1LD0RE_0RG0LF_1RB---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6572_20 : ~halts (TM_from_str "1RB1LF_1LC1RA_1LE0RD_0RA1RC_1LF0LB_0RG1RD_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LA_1RE0LD_0LA1LC_1RF0RB_0LG1LD_---0LF") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6572_21 : ~halts (TM_from_str "1RB1LF_1RC0RE_1LC0LD_1LA0LD_1RA0RG_1LE0RC_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LE_1RC0RD_1RA0RD_1LA0LG_1RE0LC_---1RF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6572_22 : ~halts (TM_from_str "1RB1LG_0LC---_1LF0RD_1LE0RC_0LC0LA_1RD0LF_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC---_1RF0LD_1RE0LC_0RC0RA_1LD0RF_---0LE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6572_23 : ~halts (TM_from_str "1RB1LG_1LC0LD_1LD1LB_1LE1LA_1RF---_1LB1RG_1RF0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0RD_1RD1RB_1RE1RA_1LF---_1RB1LG_1LF0LF") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6572_24 : ~halts (TM_from_str "1RB1LG_1RC---_1RD1RE_1RE0RB_0RF1RF_1LG0RC_0LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC---_1LD1LE_1LE0LB_0LF1LF_1RG0LC_0RA0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
