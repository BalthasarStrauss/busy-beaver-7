(* CTL7D_2991.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2991) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2991_00 : ~halts (TM_from_str "1RB---_1RC1LC_1LD0RF_0LE0RB_1RA0LG_1LD1RE_1RC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RC_1RD0LF_0RE0LB_1LA0RG_1RD1LE_1LC0RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2991_01 : ~halts (TM_from_str "1RB---_1RC1LD_0LB1RA_1RE0LE_1RF0RD_1LG1RE_1LB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RD_0RB1LA_1LE0RE_1LF0LD_1RG1LE_1RB0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2991_02 : ~halts (TM_from_str "1RB---_1RC1LE_1LD0RG_1LA1LD_1LB0LF_0RE0LB_0RE0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RE_1RD0LG_1RA1RD_1RB0RF_0LE0RB_0LE0LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2991_03 : ~halts (TM_from_str "1RB---_1RC1LF_0RD0RG_0LE0LB_1RF0LA_1LB1LD_0RB1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RF_0LD0LG_0RE0RB_1LF0RA_1RB1RD_0LB1LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2991_04 : ~halts (TM_from_str "1RB---_1RC1RB_1RD0LF_1RE0RA_1LF0RG_1LG0LC_0RE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LB_1LD0RF_1LE0LA_1RF0LG_1RG0RC_0LE0RB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2991_05 : ~halts (TM_from_str "1RB---_1RC1RE_1LD1LB_1RF0LC_1RC0LD_0RC0RG_1RF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LE_1RD1RB_1LF0RC_1LC0RD_0LC0LG_1LF0LA") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2991_06 : ~halts (TM_from_str "1RB---_1RC1RG_0RD0RB_1LE0LF_0LF0LG_0LG0RE_1RA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LG_0LD0LB_1RE0RF_0RF0RG_0RG0LE_1LA1RD") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2991_07 : ~halts (TM_from_str "1RB0LA_0LC1RF_0LD1LC_0RE1LG_1RB0LC_0RA1RF_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0RC1LF_0RD1RC_0LE1RG_1LB0RC_0LA1LF_---1RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2991_08 : ~halts (TM_from_str "1RB0LA_0RC---_0RD1RF_1LE0LD_1LC0LA_0RG1RG_1RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC---_0LD1LF_1RE0RD_1RC0RA_0LG1LG_1LA1LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2991_09 : ~halts (TM_from_str "1RB0LA_0RC---_1LB1RD_1LE0RG_0LA1LF_0LE0LD_1RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC---_1RB1LD_1RE0LG_0RA1RF_0RE0RD_1LA0LF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2991_10 : ~halts (TM_from_str "1RB0LA_0RC0LD_1LD1RE_1LA1RA_0LG0RF_0LE1RG_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC0RD_1RD1LE_1RA1LA_0RG0LF_0RE1LG_---0LB") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2991_11 : ~halts (TM_from_str "1RB0LA_0RC0RD_1LA0RE_1RE1LC_0RF0RG_1LF1RA_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC0LD_1RA0LE_1LE1RC_0LF0LG_1RF1LA_---1RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2991_12 : ~halts (TM_from_str "1RB0LA_0RC1LF_1LD1RG_1LE0LE_1RB0LD_---1LB_1RB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1RF_1RD1LG_1RE0RE_1LB0RD_---1RB_1LB0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2991_13 : ~halts (TM_from_str "1RB0LA_0RC1LF_1RD1RG_0LE---_1LB0LE_1RB1LE_0LF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1RF_1LD1LG_0RE---_1RB0RE_1LB1RE_0RF0LA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2991_14 : ~halts (TM_from_str "1RB0LA_0RC1RA_1LD0RD_1LE0RB_1LF0LA_1RG---_1RC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1LA_1RD0LD_1RE0LB_1RF0RA_1LG---_1LC1LG") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2991_15 : ~halts (TM_from_str "1RB0LA_0RC1RF_0LD1LE_1LA0RB_0RF---_0RG1RG_1RD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1LF_0RD1RE_1RA0LB_0LF---_0LG1LG_1LD0RC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2991_16 : ~halts (TM_from_str "1RB0LA_1LC0RE_0LF0LD_1RE0RB_1LD1RA_1RG1LG_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LE_0RF0RD_1LE0LB_1RD1LA_1LG1RG_1RA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2991_17 : ~halts (TM_from_str "1RB0LA_1LC0RE_1LD0LB_1RB1LF_0RD0RA_0LG---_0RD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LE_1RD0RB_1LB1RF_0LD0LA_0RG---_0LD0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2991_18 : ~halts (TM_from_str "1RB0LA_1LC0RG_1RE0LD_1RC---_0RE0RF_1LG0LC_0LG1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LG_1LE0RD_1LC---_0LE0LF_1RG0RC_0RG1RA") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2991_19 : ~halts (TM_from_str "1RB0LA_1LC1RD_1RE1LA_0RC0LB_1RF1RG_1RA1LC_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1LD_1LE1RA_0LC0RB_1LF1LG_1LA1RC_---1RB") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2991_20 : ~halts (TM_from_str "1RB0LA_1LC1RE_1RF0LD_1LA1LC_0RF---_1RG1RC_0RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1LE_1LF0RD_1RA1RC_0LF---_1LG1LC_0LA1LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2991_21 : ~halts (TM_from_str "1RB0LA_1LC1RE_1RF0LD_1RE0LE_0RB1LG_0RA1LF_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1LE_1LF0RD_1LE0RE_0LB1RG_0LA1RF_---0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2991_22 : ~halts (TM_from_str "1RB0LA_1LC1RF_0LD0LC_1RE1LD_0RB1RE_1RB1RG_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1LF_0RD0RC_1LE1RD_0LB1LE_1LB1LG_1RA---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2991_23 : ~halts (TM_from_str "1RB0LA_1LC1RF_1RD0LC_1LE0RB_1LC0LE_1RA1RG_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1LF_1LD0RC_1RE0LB_1RC0RE_1LA1LG_0LF---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2991_24 : ~halts (TM_from_str "1RB0LA_1RC---_1RD0RA_0RE0LE_0LF1RG_1LG1LF_1LC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC---_1LD0LA_0LE0RE_0RF1LG_1RG1RF_1RC0LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
