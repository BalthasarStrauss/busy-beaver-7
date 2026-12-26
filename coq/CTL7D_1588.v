(* CTL7D_1588.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1588) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1588_00 : ~halts (TM_from_str "1RB1RE_0LC1RC_1RA1LD_1LE0RC_1LF0LD_0LG1LE_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC1LC_1LA1RD_1RE0LC_1RF0RD_0RG1RE_0LC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1588_01 : ~halts (TM_from_str "1RB1RE_0LC1RC_1RA1LD_1LE0RC_1LF0LD_0LG1LE_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC1LC_1LA1RD_1RE0LC_1RF0RD_0RG1RE_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1588_02 : ~halts (TM_from_str "1RB1RE_0LC1RC_1RF1LD_1RE1LC_0LE0LD_---0RG_1RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC1LC_1LF1RD_1LE1RC_0RE0RD_---0LG_1LA1LG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1588_03 : ~halts (TM_from_str "1RB1RE_0LC1RD_1LA0LC_1LE0RA_0RG1LF_---0LG_1RA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC1LD_1RA0RC_1RE0LA_0LG1RF_---0RG_1LA0LB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1588_04 : ~halts (TM_from_str "1RB1RE_0LC1RD_1RA0LD_1LC1LF_0RF0RG_1RD0RC_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC1LD_1LA0RD_1RC1RF_0LF0LG_1LD0LC_0RC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1588_05 : ~halts (TM_from_str "1RB1RE_0LC1RE_0LD1LC_0RA0LG_1RF0RG_0RG---_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC1LE_0RD1RC_0LA0RG_1LF0LG_0LG---_1LA0RG") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1588_06 : ~halts (TM_from_str "1RB1RE_0LC1RE_1RD1LB_1LE1RF_1RG1LF_1LC0RD_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC1LE_1LD1RB_1RE1LF_1LG1RF_1RC0LD_---0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1588_07 : ~halts (TM_from_str "1RB1RE_0LC1RF_0LD1LC_0RE0RF_1RF---_0RG1RG_1RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC1LF_0RD1RC_0LE0LF_1LF---_0LG1LG_1LA0RA") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1588_08 : ~halts (TM_from_str "1RB1RE_0LC1RF_1LA1LD_0RE0LA_1LC1LB_1RG0LG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC1LF_1RA1RD_0LE0RA_1RC1RB_1LG0RG_---0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1588_09 : ~halts (TM_from_str "1RB1RE_0LC1RF_1LD0RD_1RE---_1LB0LG_1RA1LG_1LE0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC1LF_1RD0LD_1LE---_1RB0RG_1LA1RG_1RE0LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1588_10 : ~halts (TM_from_str "1RB1RE_0LC1RG_0LF0RD_0RE1RD_1LC0RA_1RF0LB_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC1LG_0RF0LD_0LE1LD_1RC0LA_1LF0RB_0LE---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1588_11 : ~halts (TM_from_str "1RB1RE_0LC1RG_1LD1LC_1RA0LG_---0RF_1LF0RC_1RG1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC1LG_1RD1RC_1LA0RG_---0LF_1RF0LC_1LG1LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1588_12 : ~halts (TM_from_str "1RB1RE_0LC1RG_1RE1LD_1RE0LC_1LC1RF_0LA0RA_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC1LG_1LE1RD_1LE0RC_1RC1LF_0RA0LA_1RF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1588_13 : ~halts (TM_from_str "1RB1RE_0LC1RG_1RF1LD_1RE0LC_0LE1RF_1LC0RA_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC1LG_1LF1RD_1LE0RC_0RE1LF_1RC0LA_1RF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1588_14 : ~halts (TM_from_str "1RB1RE_0LC1RG_1RF1LD_1RE0LC_1LC1RF_0LA0RA_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC1LG_1LF1RD_1LE0RC_1RC1LF_0RA0LA_1RF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1588_15 : ~halts (TM_from_str "1RB1RE_0RC---_0LC1LD_1RA0LF_1LC0RF_1RG1LF_0RA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC---_0RC1RD_1LA0RF_1RC0LF_1LG1RF_0LA0LC") (RWL_mod_FAR 40000 20000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1588_16 : ~halts (TM_from_str "1RB1RE_0RC---_0LD0RA_0RE0LG_1RF1RE_1LD0RG_0LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC---_0RD0LA_0LE0RG_1LF1LE_1RD0LG_0RA0RD") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1588_17 : ~halts (TM_from_str "1RB1RE_0RC---_0LD0RD_1LE1RD_0RG0LF_1LC0LA_0RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC---_0RD0LD_1RE1LD_0LG0RF_1RC0RA_0LA1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1588_18 : ~halts (TM_from_str "1RB1RE_0RC---_1LB1LD_1RA0LA_1LF0RG_0LF1LC_1RA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC---_1RB1RD_1LA0RA_1RF0LG_0RF1RC_1LA1RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1588_19 : ~halts (TM_from_str "1RB1RE_0RC---_1LB1LD_1RA0LA_1LF0RG_0RB1LC_0LF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC---_1RB1RD_1LA0RA_1RF0LG_0LB1RC_0RF1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1588_20 : ~halts (TM_from_str "1RB1RE_0RC---_1LB1LD_1RA0LA_1LF0RG_0RD1LC_0LF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC---_1RB1RD_1LA0RA_1RF0LG_0LD1RC_0RF1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1588_21 : ~halts (TM_from_str "1RB1RE_0RC---_1LD0LA_1RA0LC_1LF0RG_---1LC_1RD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC---_1RD0RA_1LA0RC_1RF0LG_---1RC_1LD0RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1588_22 : ~halts (TM_from_str "1RB1RE_0RC---_1LD0LA_1RA0LC_1LF0RG_0RD1LC_1RD1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC---_1RD0RA_1LA0RC_1RF0LG_0LD1RC_1LD1RF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1588_23 : ~halts (TM_from_str "1RB1RE_0RC---_1LD0LF_1RA0LC_0RF0RB_1RC0LG_1RB1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC---_1RD0RF_1LA0RC_0LF0LB_1LC0RG_1LB1RF") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1588_24 : ~halts (TM_from_str "1RB1RE_0RC---_1LD1LF_0LA1LE_1LD0LG_1RA0LE_0LF0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC---_1RD1RF_0RA1RE_1RD0RG_1LA0RE_0RF0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
