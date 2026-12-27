(* CTL7D_3668.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3668) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3668_00 : ~halts (TM_from_str "1RB0RE_1RC0LA_1RD0LG_0LA0RD_1LF---_0LB0LC_0LE0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0RA_1LD0RG_0RA0LD_1RF---_0RB0RC_0RE0LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3668_01 : ~halts (TM_from_str "1RB0RE_1RC0LE_1LD1RC_1RA0LE_1RF0LC_1RA0RG_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0RE_1RD1LC_1LA0RE_1LF0RC_1LA0LG_1LB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3668_02 : ~halts (TM_from_str "1RB0RE_1RC0RB_1LD0RA_0LE0LC_1LA0LF_0LG---_1RC1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0LB_1RD0LA_0RE0RC_1RA0RF_0RG---_1LC1RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3668_03 : ~halts (TM_from_str "1RB0RE_1RC0RD_1LD1RG_1RB0LE_1LD1RF_1LG---_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0LD_1RD1LG_1LB0RE_1RD1LF_1RG---_1LA0RD") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3668_04 : ~halts (TM_from_str "1RB0RE_1RC0RG_0LD1RA_1LB1LD_1RA0RF_1LD1RD_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0LG_0RD1LA_1RB1RD_1LA0LF_1RD1LD_---0RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3668_05 : ~halts (TM_from_str "1RB0RE_1RC1LD_0LB1LB_1RF1LE_1RC0LB_---1RG_0RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1RD_0RB1RB_1LF1RE_1LC0RB_---1LG_0LA1LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3668_06 : ~halts (TM_from_str "1RB0RE_1RC1RF_1LD0LC_1RA1LC_1LC0RD_---0RG_1LD0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1LF_1RD0RC_1LA1RC_1RC0LD_---0LG_1RD0LG") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3668_07 : ~halts (TM_from_str "1RB0RF_0LB0RC_1LD1LG_1LE0LG_0RF1LC_0RD1RA_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RB0LC_1RD1RG_1RE0RG_0LF1RC_0LD1LA_0RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3668_08 : ~halts (TM_from_str "1RB0RF_0LC---_1LF1LD_1LE0RA_1RC1LA_0LG1LF_1RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC---_1RF1RD_1RE0LA_1LC1RA_0RG1RF_1LE0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3668_09 : ~halts (TM_from_str "1RB0RF_0LC0RD_0LD1LC_0RE0LE_1RA0LG_1RD0RF_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC0LD_0RD1RC_0LE0RE_1LA0RG_1LD0LF_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3668_10 : ~halts (TM_from_str "1RB0RF_0LC0RD_1LA1LC_0LE1RD_---0LA_1RG0RE_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC0LD_1RA1RC_0RE1LD_---0RA_1LG0LE_1LA---") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3668_11 : ~halts (TM_from_str "1RB0RF_0LC1LE_0LD1LB_1RA1LG_1LD0RA_0LD1RE_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC1RE_0RD1RB_1LA1RG_1RD0LA_0RD1LE_1RB---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3668_12 : ~halts (TM_from_str "1RB0RF_0RC0LB_0LD1RG_1RE---_1LF1LE_1LD1LB_0RB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0RB_0RD1LG_1LE---_1RF1RE_1RD1RB_0LB1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3668_13 : ~halts (TM_from_str "1RB0RF_0RC0RA_1LD1RG_1LE0LE_1RB0LD_0LD0LD_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0LA_1RD1LG_1RE0RE_1LB0RD_0RD0RD_---1LD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3668_14 : ~halts (TM_from_str "1RB0RF_0RC0RD_1LA---_1LE0RA_1LF0LG_0LG0LE_0RC1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0LD_1RA---_1RE0LA_1RF0RG_0RG0RE_0LC1RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3668_15 : ~halts (TM_from_str "1RB0RF_0RC1RA_1LD1RB_1LE0LE_0LF0LD_1LB0LG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC1LA_1RD1LB_1RE0RE_0RF0RD_1RB0RG_0RA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3668_16 : ~halts (TM_from_str "1RB0RF_0RC1RD_1LC1RD_1RA1LE_1LB0LE_1RA0RG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC1LD_1RC1LD_1LA1RE_1RB0RE_1LA0LG_0RE---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3668_17 : ~halts (TM_from_str "1RB0RF_0RC1RG_0RD0LF_0LE1RA_1LF---_1LC0LC_0RF1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC1LG_0LD0RF_0RE1LA_1RF---_1RC0RC_0LF1LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3668_18 : ~halts (TM_from_str "1RB0RF_1LB0LC_1RC1LD_1RA0LE_1RG0LC_1RG---_1RD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RB0RC_1LC1RD_1LA0RE_1LG0RC_1LG---_1LD0LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3668_19 : ~halts (TM_from_str "1RB0RF_1LB1RC_1RG1LD_---0RE_0LF1LE_1RC0LC_1LE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RB1LC_1LG1RD_---0LE_0RF1RE_1LC0RC_1RE0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3668_20 : ~halts (TM_from_str "1RB0RF_1LC---_0LG1LD_1RE0LF_1RA0RD_1RD1LC_1RC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC---_0RG1RD_1LE0RF_1LA0LD_1LD1RC_1LC1RG") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3668_21 : ~halts (TM_from_str "1RB0RF_1LC0LA_0RF0LD_1LE0RG_0LC0LB_1RD1RA_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RA_0LF0RD_1RE0LG_0RC0RB_1LD1LA_0LC---") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3668_22 : ~halts (TM_from_str "1RB0RF_1LC0LB_0LD1LB_1RE0RD_1RA1RG_1LF0LD_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RB_0RD1RB_1LE0LD_1LA1LG_1RF0RD_---0LE") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3668_23 : ~halts (TM_from_str "1RB0RF_1LC0LC_1LD1LB_1RE1LG_1RA0LF_1RE1LE_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RC_1RD1RB_1LE1RG_1LA0RF_1LE1RE_---0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3668_24 : ~halts (TM_from_str "1RB0RF_1LC0LE_0LD0RD_1LA1LB_1RG1LF_0LE0LG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RE_0RD0LD_1RA1RB_1LG1RF_0RE0RG_0LA---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
