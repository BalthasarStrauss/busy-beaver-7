(* CTL7D_6552.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6552) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6552_00 : ~halts (TM_from_str "1RB0LA_1LC1RD_1RD0LC_0RE1RG_0LF0RF_1LA0RA_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1LD_1LD0RC_0LE1LG_0RF0LF_1RA0LA_0LC---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6552_01 : ~halts (TM_from_str "1RB0LA_1RC1RE_1RD1RA_0LE0RF_1LA0LB_0RG---_0RC1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LE_1LD1LA_0RE0LF_1RA0RB_0LG---_0LC1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6552_02 : ~halts (TM_from_str "1RB0LA_1RC1RE_1RD1RA_0LE0RF_1LA0LB_0RG---_1LF0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LE_1LD1LA_0RE0LF_1RA0RB_0LG---_1RF0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6552_03 : ~halts (TM_from_str "1RB0LB_0LC1RE_0RD1LC_1RD1LB_0RF1RE_1RG1RA_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC1LE_0LD1RC_1LD1RB_0LF1LE_1LG1LA_0LA---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6552_04 : ~halts (TM_from_str "1RB0LB_1LC0RC_1RE1LD_1RB1LG_0RF1RA_1RA---_0LD1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LC_1LE1RD_1LB1RG_0LF1LA_1LA---_0RD1LC") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6552_05 : ~halts (TM_from_str "1RB0LB_1LC1RB_---0LD_1LE0RF_1RF0LE_1LG0RD_0RG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LB_---0RD_1RE0LF_1LF0RE_1RG0LD_0LG0RA") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6552_06 : ~halts (TM_from_str "1RB0LB_1RC0LA_0RD1RC_0RE0RG_1LF1RF_1LA---_0LA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RA_0LD1LC_0LE0LG_1RF1LF_1RA---_0RA1LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6552_07 : ~halts (TM_from_str "1RB0LC_0LC0LF_1LE0RD_1LB0RC_1RD0LE_1RB1LG_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC0RF_1RE0LD_1RB0LC_1LD0RE_1LB1RG_---1LA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6552_08 : ~halts (TM_from_str "1RB0LC_1LA0LD_1LA0LB_1RE0RD_1RF---_1RG0RA_1LF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0RD_1RA0RB_1LE0LD_1LF---_1LG0LA_1RF0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6552_09 : ~halts (TM_from_str "1RB0LC_1LA0LD_1LA0LB_1RF0RE_1RD---_1RG0RA_1LF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0RD_1RA0RB_1LF0LE_1LD---_1LG0LA_1RF0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6552_10 : ~halts (TM_from_str "1RB0LC_1LC---_0RE1LD_0LC1LD_0RF1RE_1RA0RG_1LB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC---_0LE1RD_0RC1RD_0LF1LE_1LA0LG_1RB0RB") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6552_11 : ~halts (TM_from_str "1RB0LC_1LC0RE_1LA1LD_1LB1RE_0RA1RF_0RG0LG_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LE_1RA1RD_1RB1LE_0LA1LF_0LG0RG_---1LC") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6552_12 : ~halts (TM_from_str "1RB0LC_1LC1RB_0LF0RD_---0RE_0RB1RG_1LG0LB_1LA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LB_0RF0LD_---0LE_0LB1LG_1RG0RB_1RA1LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6552_13 : ~halts (TM_from_str "1RB0LC_1RC---_0LD1LC_0RE1LC_0RF0LF_1RA1RG_1RE0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC---_0RD1RC_0LE1RC_0LF0RF_1LA1LG_1LE0LF") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6552_14 : ~halts (TM_from_str "1RB0LC_1RC1RA_1RD0RG_1LE1LD_---0LF_0RA1LF_1RC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LA_1LD0LG_1RE1RD_---0RF_0LA1RF_1LC0RD") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6552_15 : ~halts (TM_from_str "1RB0LD_0RC1RF_1LD1LG_0LE0LA_0RF1LD_1RG---_0RA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LF_1RD1RG_0RE0RA_0LF1RD_1LG---_0LA0LG") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6552_16 : ~halts (TM_from_str "1RB0LD_1RC0RB_0LD1RG_0RF0LE_1LA1RD_0LE0RD_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LB_0RD1LG_0LF0RE_1RA1LD_0RE0LD_1LE---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6552_17 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA0LA_0LC0LB_1RF---_0RG0RD_1RB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LE_1RA0RA_0RC0RB_1LF---_0LG0LD_1LB1LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6552_18 : ~halts (TM_from_str "1RB0LD_1RC1LB_1RD0LE_1LA0LA_1RB1RF_0RE1RG_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1RB_1LD0RE_1RA0RA_1LB1LF_0LE1LG_0RB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6552_19 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LD0RE_1RC0LA_1RF---_0RG0RD_1RB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LF_1RD0LE_1LC0RA_1LF---_0LG0LD_1LB1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6552_20 : ~halts (TM_from_str "1RB0LD_1RC1RG_1LD1RE_0RB0LA_0LF0RF_0RD1RA_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LG_1RD1LE_0LB0RA_0RF0LF_0LD1LA_---1RA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6552_21 : ~halts (TM_from_str "1RB0LE_0LC1LE_0RA1LD_0LC1LD_0RF1RE_1RG1RA_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC1RE_0LA1RD_0RC1RD_0LF1LE_1LG1LA_0LD---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6552_22 : ~halts (TM_from_str "1RB0LE_0RC0RD_1RD0LD_1LC0RA_1LF0LG_1LB1LA_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LD_1LD0RD_1RC0LA_1RF0RG_1RB1RA_1LF---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6552_23 : ~halts (TM_from_str "1RB0LE_0RC1LA_1LC1RD_1LB1RE_1LF0RB_---0LG_1LD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1RA_1RC1LD_1RB1LE_1RF0LB_---0RG_1RD0RA") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6552_24 : ~halts (TM_from_str "1RB0LE_1LC0LA_0LD1RD_1RE0RD_1RF0LG_1LB1RB_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0RA_0RD1LD_1LE0LD_1LF0RG_1RB1LB_---1RC") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
