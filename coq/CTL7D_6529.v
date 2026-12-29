(* CTL7D_6529.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6529) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6529_00 : ~halts (TM_from_str "1RB0RC_1LA0LE_1RE0LD_1LC0LE_1LC1LF_---0RG_1RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA0RE_1LE0RD_1RC0RE_1RC1RF_---0LG_1LA1LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6529_01 : ~halts (TM_from_str "1RB0RC_1LA0LF_1RF0LD_1LE0RB_0LB1RC_1LB1RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA0RF_1LF0RD_1RE0LB_0RB1LC_1RB1LG_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6529_02 : ~halts (TM_from_str "1RB0RC_1LC0LE_1RE0RD_---0LE_1LF1RG_0LB0LE_0RA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0RE_1LE0LD_---0RE_1RF1LG_0RB0RE_0LA0LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6529_03 : ~halts (TM_from_str "1RB0RC_1LC1RB_1RD1LD_1LE1RE_1RF0LC_0RG0RG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LB_1LD1RD_1RE1LE_1LF0RC_0LG0LG_---0LA") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6529_04 : ~halts (TM_from_str "1RB0RD_0LC0LA_1LF1LA_0LE1RG_0RB0RF_1RC0LC_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0RC0RA_1RF1RA_0RE1LG_0LB0LF_1LC0RC_1LE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6529_05 : ~halts (TM_from_str "1RB0RD_1LB1LC_1RA1LG_1LF1RE_1RF---_0LA0RG_1RF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RB1RC_1LA1RG_1RF1LE_1LF---_0RA0LG_1LF0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 3)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6529_06 : ~halts (TM_from_str "1RB0RD_1RC0LF_1LD0LE_0RF0LE_1RF0LC_1RA0RG_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0RF_1RD0RE_0LF0RE_1LF0RC_1LA0LG_1RF---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6529_07 : ~halts (TM_from_str "1RB0RD_1RC1RG_1LA0LE_---0LE_1LF0RA_1LB0LF_0RE1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1LG_1RA0RE_---0RE_1RF0LA_1RB0RF_0LE1RA") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6529_08 : ~halts (TM_from_str "1RB0RE_1LC0LD_1LE1LA_1LG0RE_1RA0LF_0LD---_0LC0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RD_1RE1RA_1RG0LE_1LA0RF_0RD---_0RC0LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6529_09 : ~halts (TM_from_str "1RB0RE_1LC1LB_1RD0LB_0RA1RA_1RF0LF_1RG0LB_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RB_1LD0RB_0LA1LA_1LF0RF_1LG0RB_0LD---") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6529_10 : ~halts (TM_from_str "1RB0RF_0LC1RE_0RD1LC_0RB1LB_1LF1RE_1RG1RA_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC1LE_0LD1RC_0LB1RB_1RF1LE_1LG1LA_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6529_11 : ~halts (TM_from_str "1RB0RF_0LC1RE_0RD1LC_1RE1LB_1LF1RE_1RG1RA_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC1LE_0LD1RC_1LE1RB_1RF1LE_1LG1LA_0LA---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6529_12 : ~halts (TM_from_str "1RB0RF_1LC1RG_1RE1LD_0LC1LD_0LA1RE_1RG---_0RA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LG_1LE1RD_0RC1RD_0RA1LE_1LG---_0LA0LB") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6529_13 : ~halts (TM_from_str "1RB0RG_0LC1LD_0RA0LD_0RE1LE_1LF0LA_1RE1RC_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC1RD_0LA0RD_0LE1RE_1RF0RA_1LE1LC_1LF---") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6529_14 : ~halts (TM_from_str "1RB0RG_0LC1RF_1RE0LD_1LC1LD_1LF1RE_---1LG_0RD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC1LF_1LE0RD_1RC1RD_1RF1LE_---1RG_0LD1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6529_15 : ~halts (TM_from_str "1RB0RG_1RC---_1RD0RE_1LE1LD_1RA0LF_1LC0LD_1RG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC---_1LD0LE_1RE1RD_1LA0RF_1RC0RD_1LG1LA") (RWL_mod_FAR 20000 10000 2 3200 2 3 3 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6529_16 : ~halts (TM_from_str "1RB0RG_1RC1LB_0LD1RA_0LB0LE_---0LF_1RD1LF_0RB1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1RB_0RD1LA_0RB0RE_---0RF_1LD1RF_0LB1RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6529_17 : ~halts (TM_from_str "1RB0RG_1RC1RE_1LD1LC_1RB0LC_0RA0RF_0RC0LE_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LE_1RD1RC_1LB0RC_0LA0LF_0LC0RE_---1LF") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6529_18 : ~halts (TM_from_str "1RB1LA_1LC0RC_1LE1RD_1RF0RB_1LF0LC_0RG1LB_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LC_1RE1LD_1LF0LB_1RF0RC_0LG1RB_---0LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6529_19 : ~halts (TM_from_str "1RB1LA_1LC1RE_1RA1LD_0LB0LB_0RF0RC_---0RG_0LB1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC1LE_1LA1RD_0RB0RB_0LF0LC_---0LG_0RB1LB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6529_20 : ~halts (TM_from_str "1RB1LA_1RC0LF_1LD0LD_0LE0LC_0RF1RG_1RA1RE_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0RF_1RD0RD_0RE0RC_0LF1LG_1LA1LE_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6529_21 : ~halts (TM_from_str "1RB1LA_1RC1LG_1RD0RA_1RE---_1LE0LF_1LB0LF_1RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1RG_1LD0LA_1LE---_1RE0RF_1RB0RF_1LA0LE") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6529_22 : ~halts (TM_from_str "1RB1LB_0LC0RE_---0RD_1LE0RF_0LF0LA_1LG0RD_1RD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RC0LE_---0LD_1RE0LF_0RF0RA_1RG0LD_1LD0RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6529_23 : ~halts (TM_from_str "1RB1LC_0RC0RB_1LC1RD_0RE1LE_---0LF_1RA1LG_1LF0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC0LB_1RC1LD_0LE1RE_---0RF_1LA1RG_1RF0RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6529_24 : ~halts (TM_from_str "1RB1LC_1RC0LD_1LB0RE_1LF1RE_0RD0RB_1LE1LG_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0RD_1RB0LE_1RF1LE_0LD0LB_1RE1RG_1RA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
