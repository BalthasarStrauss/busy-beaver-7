(* CTL7D_6745.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6745) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6745_00 : ~halts (TM_from_str "1RB1LA_1RC0LE_0RD0RC_1LE1RD_1RF0LA_0RG1RF_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0RE_0LD0LC_1RE1LD_1LF0RA_0LG1LF_1RD---") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6745_01 : ~halts (TM_from_str "1RB1LA_1RC0RC_1RD0RG_0RE1LA_1LF---_0LF1LD_0RE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LC_1LD0LG_0LE1RA_1RF---_0RF1RD_0LE0RA") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6745_02 : ~halts (TM_from_str "1RB1LA_1RC0RD_0LB---_1RE1LD_0RF1RG_1LF0LD_0RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LD_0RB---_1LE1RD_0LF1LG_1RF0RD_0LA0RG") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6745_03 : ~halts (TM_from_str "1RB1LA_1RC0RD_1LD1LA_1LE1RD_0LF0LA_---0LG_1LB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LD_1RD1RA_1RE1LD_0RF0RA_---0RG_1RB0RC") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6745_04 : ~halts (TM_from_str "1RB1LA_1RC0RE_1RD0RF_0LA0LG_1LF1RE_1LD0LA_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LE_1LD0LF_0RA0RG_1RF1LE_1RD0RA_---0RE") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6745_05 : ~halts (TM_from_str "1RB1LA_1RC1LD_1LD0RE_1RG0LA_1RF1LD_---1LC_0RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1RD_1RD0LE_1LG0RA_1LF1RD_---1RC_0LA0LD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6745_06 : ~halts (TM_from_str "1RB1LA_1RC1LD_1LD1RE_1RF0LA_0LE0RD_---1RG_1RA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1RD_1RD1LE_1LF0RA_0RE0LD_---1LG_1LA1RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6745_07 : ~halts (TM_from_str "1RB1LB_0LC0LF_---0RD_1LE0RF_0LF0LA_1LG0RD_1RD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RC0RF_---0LD_1RE0LF_0RF0RA_1RG0LD_1LD0RG") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6745_08 : ~halts (TM_from_str "1RB1LB_0RC0RF_1RD0LF_0RE0RF_1LF1RG_1LC0LA_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0LF_1LD0RF_0LE0LF_1RF1LG_1RC0RA_1RD---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6745_09 : ~halts (TM_from_str "1RB1LB_0RC1RD_1LA1RE_1RC0LD_0RC1RF_0RG---_0LC0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC1LD_1RA1LE_1LC0RD_0LC1LF_0LG---_0RC0LB") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6745_10 : ~halts (TM_from_str "1RB1LB_0RC1RD_1LA1RE_1RC0LD_0RC1RF_0RG---_1LG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC1LD_1RA1LE_1LC0RD_0LC1LF_0LG---_1RG0LB") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6745_11 : ~halts (TM_from_str "1RB1LB_1LC0LB_1RE1RD_0RF0LA_0LA0LF_1LB0RG_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0RB_1LE1LD_0LF0RA_0RA0RF_1RB0LG_1LC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6745_12 : ~halts (TM_from_str "1RB1LB_1LC0LD_---1RA_1LE0RF_1RF0LE_1LG0RD_1RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0RD_---1LA_1RE0LF_1LF0RE_1RG0LD_1LA0RA") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6745_13 : ~halts (TM_from_str "1RB1LB_1LC0LG_0RE1RD_0RF0LA_0LA1RC_1LE0RG_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0RG_0LE1LD_0LF0RA_0RA1LC_1RE0LG_1RC---") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6745_14 : ~halts (TM_from_str "1RB1LB_1LC0RG_0RE0LD_1LC0LA_1LF1RE_1RB1LD_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0LG_0LE0RD_1RC0RA_1RF1LE_1LB1RD_---0LF") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6745_15 : ~halts (TM_from_str "1RB1LB_1LC1RC_---0LD_1LE0RF_1RF0LE_1LG0RD_0RG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC1LC_---0RD_1RE0LF_1LF0RE_1RG0LD_0LG0RA") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6745_16 : ~halts (TM_from_str "1RB1LB_1RC0LA_0RD1RE_1LA0LD_1RF---_0RG0RC_0LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0RA_0LD1LE_1RA0RD_1LF---_0LG0LC_0RG1LA") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6745_17 : ~halts (TM_from_str "1RB1LB_1RC0LE_1RD1RF_1LE0RG_1RA0LA_0RE1RA_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0RE_1LD1LF_1RE0LG_1LA0RA_0LE1LA_1LF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6745_18 : ~halts (TM_from_str "1RB1LB_1RC0LF_0LD0LB_1LE1LD_1RF0LC_---1RG_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0RF_0RD0RB_1RE1RD_1LF0RC_---1LG_0LA1LG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6745_19 : ~halts (TM_from_str "1RB1LB_1RC1RB_1LD0RF_1LC1LE_1RA0RA_---0RG_0RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC1LB_1RD0LF_1RC1RE_1LA0LA_---0LG_0LD0RD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6745_20 : ~halts (TM_from_str "1RB1LB_1RC1RD_1LD1RA_0RB1LE_1LG0RF_0LA0LC_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC1LD_1RD1LA_0LB1RE_1RG0LF_0RA0RC_---0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6745_21 : ~halts (TM_from_str "1RB1LC_0LA0RA_0LD0LE_0RA1RE_1LF1RF_1LG0RE_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA0LA_0RD0RE_0LA1LE_1RF1LF_1RG0LE_---0RA") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6745_22 : ~halts (TM_from_str "1RB1LC_0LA0RD_1LD0LA_1RE0LC_0RF0RD_0RA0RG_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA0LD_1RD0RA_1LE0RC_0LF0LD_0LA0LG_1LD---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6745_23 : ~halts (TM_from_str "1RB1LC_0LA0RE_0RD1LE_1LA1RC_0LF0RF_0RB0LG_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA0LE_0LD1RE_1RA1LC_0RF0LF_0LB0RG_1RE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6745_24 : ~halts (TM_from_str "1RB1LC_0LA0RG_0LD0LE_0RE0LA_1LF0RE_1LA---_0RB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA0LG_0RD0RE_0LE0RA_1RF0LE_1RA---_0LB1RA") (RWL_mod_FAR 40000 20000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
