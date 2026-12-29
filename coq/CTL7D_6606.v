(* CTL7D_6606.v — 22 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6606) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6606_00 : ~halts (TM_from_str "1RB1RC_0RC0RD_0LD0LC_1LE0RE_1RA1LF_1LG0LC_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC0LD_0RD0RC_1RE0LE_1LA1RF_1RG0RC_0RE---") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6606_01 : ~halts (TM_from_str "1RB1RC_0RC0RF_1RD0RA_0LE1RG_1LB1LE_---0LC_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC0LF_1LD0LA_0RE1LG_1RB1RE_---0RC_0LA1LG") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6606_02 : ~halts (TM_from_str "1RB1RC_1LA0LE_0RE1LD_1LA0RB_1LF0RG_1LA0LD_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA0RE_0LE1RD_1RA0LB_1RF0LG_1RA0RD_1LA---") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6606_03 : ~halts (TM_from_str "1RB1RC_1LA0LF_0RG0LD_1RA1LE_1LA0LB_---0RD_1LE0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA0RF_0LG0RD_1LA1RE_1RA0RB_---0LD_1RE0LB") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6606_04 : ~halts (TM_from_str "1RB1RC_1RC0LB_0LD0RF_---1LE_1LD0LA_1RG1RA_1RB0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0RB_0RD0LF_---1RE_1RD0RA_1LG1LA_1LB0LB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6606_05 : ~halts (TM_from_str "1RB1RD_1RC0RF_1LD0LD_1RB0LE_0LC0LB_1RG---_0RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0LF_1RD0RD_1LB0RE_0RC0RB_1LG---_0LA0LE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6606_06 : ~halts (TM_from_str "1RB1RD_1RC1LG_1RD0LE_1LE1RA_0LB1LF_0LB1LC_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1RG_1LD0RE_1RE1LA_0RB1RF_0RB1RC_---0LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6606_07 : ~halts (TM_from_str "1RB1RE_1LC1RD_0LD0LB_1LA1LG_---0RF_1RC0RA_0LC1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LD_0RD0RB_1RA1RG_---0LF_1LC0LA_0RC1LE") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6606_08 : ~halts (TM_from_str "1RB1RE_1RC---_1LD0RE_0RE0LD_1LF1RG_1LC1RA_0RA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC---_1RD0LE_0LE0RD_1RF1LG_1RC1LA_0LA1LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6606_09 : ~halts (TM_from_str "1RB1RF_0LC0LA_1LE0RD_1LB0RC_1RD0LE_0LG0LC_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC0RA_1RE0LD_1RB0LC_1LD0RE_0RG0RC_---1RF") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6606_10 : ~halts (TM_from_str "1RB1RF_0LC0LD_1RC1LB_1LA0RE_1RA---_0RG0LC_1LD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC0RD_1LC1RB_1RA0LE_1LA---_0LG0RC_1RD0LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6606_11 : ~halts (TM_from_str "1RB1RF_0LC0LG_0RE1LD_0LC0LB_1RA---_0RG1RD_1LD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC0RG_0LE1RD_0RC0RB_1LA---_0LG1LD_1RD0LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6606_12 : ~halts (TM_from_str "1RB1RF_0LC1RD_0LD0RC_1RE0LG_0RF---_1LC1RA_1LC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC1LD_0RD0LC_1LE0RG_0LF---_1RC1LA_1RC0RF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6606_13 : ~halts (TM_from_str "1RB1RF_1RC0RD_0LD0LC_1RF1RE_1LC---_1RG1LF_0RA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0LD_0RD0RC_1LF1LE_1RC---_1LG1RF_0LA0LB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6606_14 : ~halts (TM_from_str "1RB1RF_1RC1RG_1LD0LD_0RA0LE_1LF1LD_0RB0LC_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1LG_1RD0RD_0LA0RE_1RF1RD_0LB0RC_1LA---") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6606_15 : ~halts (TM_from_str "1RB1RF_1RC1RG_1LD0RA_0LA0LE_1LF0RC_0LD1LC_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1LG_1RD0LA_0RA0RE_1RF0LC_0RD1RC_0LB---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6606_16 : ~halts (TM_from_str "1RB1RG_0LC0LE_0RF1LD_1LA0LB_1LD0RF_1RA---_0RE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC0RE_0LF1RD_1RA0RB_1RD0LF_1LA---_0LE0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6606_17 : ~halts (TM_from_str "1RB1RG_1LC0LD_1RB0RB_1LE0RF_1LC0LB_1RA---_0RD1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RD_1LB0LB_1RE0LF_1RC0RB_1LA---_0LD1RC") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6606_18 : ~halts (TM_from_str "1RB1RG_1LC0LE_1LA0LD_0LB0RG_1LD1RF_1RE---_0RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RE_1RA0RD_0RB0LG_1RD1LF_1LE---_0LA0RA") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6606_19 : ~halts (TM_from_str "1RB1RG_1LC0RE_1LD1RD_0LE0RC_1RF0LD_0LF1RA_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LE_1RD1LD_0RE0LC_1LF0RD_0RF1LA_0RC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6606_20 : ~halts (TM_from_str "1RB1RG_1LC1RF_1RE1LD_0LC1LD_1LF1RE_0RA0RB_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LF_1LE1RD_0RC1RD_1RF1LE_0LA0LB_1RF---") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6606_21 : ~halts (TM_from_str "1RB1RG_1RC0RA_0LD0RB_1LB1LE_1LF0LF_0LD0LD_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LA_0RD0LB_1RB1RE_1RF0RF_0RD0RD_0LE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
