(* CTL7D_6600.v — 18 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6600) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6600_00 : ~halts (TM_from_str "1RB1LG_0RC0RA_0RD0RC_1RE0LE_1LE0LF_0LG---_0LG1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0LA_0LD0LC_1LE0RE_1RE0RF_0RG---_0RG1RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6600_01 : ~halts (TM_from_str "1RB1LG_1LC0RD_1RD0LC_1LE0RB_0LB0RF_1LA0LF_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LD_1LD0RC_1RE0LB_0RB0LF_1RA0RF_---1LF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6600_02 : ~halts (TM_from_str "1RB1LG_1LC0RF_1RD0LC_0LE0RB_0LB1LA_1LE0RB_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LF_1LD0RC_0RE0LB_0RB1RA_1RE0LB_---1LC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6600_03 : ~halts (TM_from_str "1RB1RA_0LC0LD_1RA1LD_1LC1RE_0RF0LB_1RD1RG_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RC0RD_1LA1RD_1RC1LE_0LF0RB_1LD1LG_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 3 3 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6600_04 : ~halts (TM_from_str "1RB1RC_0LC1RG_0RA1RD_1LC0RE_1LF0RD_0LF0LD_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RC1LG_0LA1LD_1RC0LE_1RF0LD_0RF0RD_0LA---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6600_05 : ~halts (TM_from_str "1RB1RC_1LA0LF_0RE0LD_0LE0RD_1LB0RG_1LA0RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA0RF_0LE0RD_0RE0LD_1RB0LG_1RA0LG_1LA---") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6600_06 : ~halts (TM_from_str "1RB1RC_1LA0LF_0RF0LD_0RD1LE_1LA0LB_1LD0RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA0RF_0LF0RD_0LD1RE_1RA0RB_1RD0LG_1LA---") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6600_07 : ~halts (TM_from_str "1RB1RC_1LA0LF_0RF0LD_1LA1LE_1LA0LB_1LD0RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA0RF_0LF0RD_1RA1RE_1RA0RB_1RD0LG_1LA---") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6600_08 : ~halts (TM_from_str "1RB1RE_0RC0RG_1LC1LD_0LE1LD_0LF0RF_1RA0LE_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0LG_1RC1RD_0RE1RD_0RF0LF_1LA0RE_---0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6600_09 : ~halts (TM_from_str "1RB1RE_1LC0RC_1RA0LD_1LB1LC_0RG0RF_1RA---_0LC1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LC_1LA0RD_1RB1RC_0LG0LF_1LA---_0RC1LC") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6600_10 : ~halts (TM_from_str "1RB1RE_1LC0RF_1RD0LB_---0RE_1RA1RG_0LA0RF_1RC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LF_1LD0RB_---0LE_1LA1LG_0RA0LF_1LC1LB") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6600_11 : ~halts (TM_from_str "1RB1RE_1LC0RG_1LA0LD_0LE1LF_1RA0RA_1LC0LD_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LG_1RA0RD_0RE1RF_1LA0LA_1RC0RD_---1LA") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6600_12 : ~halts (TM_from_str "1RB1RF_0LC0LG_0RE1LD_0LC0LB_1RA---_0RG1LD_1LD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC0RG_0LE1RD_0RC0RB_1LA---_0LG1RD_1RD0LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6600_13 : ~halts (TM_from_str "1RB1RF_0LC0RF_0LE1LD_1LB1RE_1RD0RD_1RG1RA_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC0LF_0RE1RD_1RB1LE_1LD0LD_1LG1LA_---0LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6600_14 : ~halts (TM_from_str "1RB1RF_0RC0RG_1LD1RD_0LE0RC_1RF0LD_1RB0LD_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0LG_1RD1LD_0RE0LC_1LF0RD_1LB0RD_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6600_15 : ~halts (TM_from_str "1RB1RF_1LC1RE_0LF0LD_0RE0RA_0RB1RA_1RG0LB_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LE_0RF0RD_0LE0LA_0LB1LA_1LG0RB_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6600_16 : ~halts (TM_from_str "1RB1RF_1RC---_1LD1RE_1LE1RD_0RA0LD_0RG1RA_1LG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC---_1RD1LE_1RE1LD_0LA0RD_0LG1LA_1RG0LC") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6600_17 : ~halts (TM_from_str "1RB1RG_0RC0LA_1LD0LD_0RE0LC_0LF1RF_1LC1RA_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0RA_1RD0RD_0LE0RC_0RF1LF_1RC1LA_0LB---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
