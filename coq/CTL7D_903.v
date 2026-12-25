(* CTL7D_903.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 903) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_903_00 : ~halts (TM_from_str "1RB0LC_1LC0RE_0RF1LD_1LA1LF_1RA1RB_1RE1LG_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LE_0LF1RD_1RA1RF_1LA1LB_1LE1RG_1LE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_903_01 : ~halts (TM_from_str "1RB0LC_1LC0RE_0RF1LD_1LE---_0LC0LG_1RE0RA_1LF1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LE_0LF1RD_1RE---_0RC0RG_1LE0LA_1RF1LC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_903_02 : ~halts (TM_from_str "1RB0LC_1LC0RF_1LG0LD_1LE1RE_0LF---_0RB1LA_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LF_1RG0RD_1RE1LE_0RF---_0LB1RA_1RA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_903_03 : ~halts (TM_from_str "1RB0LC_1LC1RD_1LA0LB_1LD0RE_1RF1LE_1RG0RB_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LD_1RA0RB_1RD0LE_1LF1RE_1LG0LB_---1RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_903_04 : ~halts (TM_from_str "1RB0LC_1RC---_1LD0RE_0RG1LC_0LA0RF_0LD1RE_0RB1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC---_1RD0LE_0LG1RC_0RA0LF_0RD1LE_0LB1RE") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_903_05 : ~halts (TM_from_str "1RB0LC_1RC---_1RD0RG_1LE0RC_0RA0LF_0LE1LD_0LB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC---_1LD0LG_1RE0LC_0LA0RF_0RE1RD_0RB0RE") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_903_06 : ~halts (TM_from_str "1RB0LC_1RC0RA_1LA0LD_1LE0RC_0RF0LF_0LB1LG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LA_1RA0RD_1RE0LC_0LF0RF_0RB1RG_0RA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_903_07 : ~halts (TM_from_str "1RB0LC_1RC0RA_1LD1RF_0LE0LD_1LA0RC_1RA1RG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LA_1RD1LF_0RE0RD_1RA0LC_1LA1LG_0LC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_903_08 : ~halts (TM_from_str "1RB0LC_1RC0RB_1LD0RA_0LE0LC_1LA1LF_1LA1LG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LB_1RD0LA_0RE0RC_1RA1RF_1RA1RG_0RE---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_903_09 : ~halts (TM_from_str "1RB0LC_1RC0RC_1LD1RG_1LE0LE_0LF0LD_1RF0RC_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LC_1RD1LG_1RE0RE_0RF0RD_1LF0LC_1LA---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_903_10 : ~halts (TM_from_str "1RB0LC_1RC0RF_1RD1LA_0LE0RG_1LD0LA_0LA0RE_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LF_1LD1RA_0RE0LG_1RD0RA_0RA0LE_0LF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_903_11 : ~halts (TM_from_str "1RB0LC_1RC1LB_0RD1RC_1LE1RD_0LA1LF_---1LG_0LB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1RB_0LD1LC_1RE1LD_0RA1RF_---1RG_0RB0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_903_12 : ~halts (TM_from_str "1RB0LC_1RC1LB_1LD0LC_0RE1RD_1LA1RF_1RG0RD_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1RB_1RD0RC_0LE1LD_1RA1LF_1LG0LD_1LA---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_903_13 : ~halts (TM_from_str "1RB0LC_1RC1LG_1RD1LA_0RE0LG_0RF1RC_1LC---_1LC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1RG_1LD1RA_0LE0RG_0LF1LC_1RC---_1RC1RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_903_14 : ~halts (TM_from_str "1RB0LC_1RC1RE_1LA0LD_0LC0RA_1RF0RE_1RG0RB_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LE_1RA0RD_0RC0LA_1LF0LE_1LG0LB_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_903_15 : ~halts (TM_from_str "1RB0LC_1RC1RG_1LD1LC_0LE0LD_1RF0RB_1RE0LC_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LG_1RD1RC_0RE0RD_1LF0LB_1LE0RC_---1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_903_16 : ~halts (TM_from_str "1RB0LC_1RC1RG_1LD1LC_0LE0LD_1RF0RB_1RE1LG_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LG_1RD1RC_0RE0RD_1LF0LB_1LE1RG_---1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_903_17 : ~halts (TM_from_str "1RB0LD_0LB1RC_1LA0RC_1LE1LF_1LF1RD_1LC0LG_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RB1LC_1RA0LC_1RE1RF_1RF1LD_1RC0RG_---0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_903_18 : ~halts (TM_from_str "1RB0LD_0LC---_0RF1LD_0LE0RA_1RC1LD_1RG1RC_1LE0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC---_0LF1RD_0RE0LA_1LC1RD_1LG1LC_1RE0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_903_19 : ~halts (TM_from_str "1RB0LD_0LC0LB_1LD1RC_0LF1LE_1LA0RD_1RG0RC_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC0RB_1RD1LC_0RF1RE_1RA0LD_1LG0LC_0LF---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_903_20 : ~halts (TM_from_str "1RB0LD_0LC0RF_---1LD_1LE1LG_1LA0RA_1LB0RD_1RF0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC0LF_---1RD_1RE1RG_1RA0LA_1RB0LD_1LF0RF") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_903_21 : ~halts (TM_from_str "1RB0LD_0RC0LA_0LD1RF_1RE0LA_1LF1RG_0RD1LD_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0RA_0RD1LF_1LE0RA_1RF1LG_0LD1RD_---1LB") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_903_22 : ~halts (TM_from_str "1RB0LD_0RC0LF_1LD0LA_1LE1LG_0RB1LA_1RE0LB_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0RF_1RD0RA_1RE1RG_0LB1RA_1LE0RB_---1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_903_23 : ~halts (TM_from_str "1RB0LD_0RC0LF_1LD0RA_1LE0LC_0LA1LB_0RF1LG_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0RF_1RD0LA_1RE0RC_0RA1RB_0LF1RG_1LC---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_903_24 : ~halts (TM_from_str "1RB0LD_0RC0RB_1LD0RA_1LE1RB_0LG0LF_0RG---_1LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LB_1RD0LA_1RE1LB_0RG0RF_0LG---_1RA0RB") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
