(* CTL7D_3458.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3458) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3458_00 : ~halts (TM_from_str "1RB1RE_1LC0RA_0LC1LD_1RE0LG_---0RF_1RG0LC_1RB1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LA_0RC1RD_1LE0RG_---0LF_1LG0RC_1LB1RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3458_01 : ~halts (TM_from_str "1RB1RE_1LC0RA_0LE0LD_1LA1LG_1LF0LB_0LD0LE_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LA_0RE0RD_1RA1RG_1RF0RB_0RD0RE_0LE---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3458_02 : ~halts (TM_from_str "1RB1RE_1LC0RA_1LD1LB_1LE0LF_1RB0RB_1LC0LG_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LA_1RD1RB_1RE0RF_1LB0LB_1RC0RG_0RB---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3458_03 : ~halts (TM_from_str "1RB1RE_1LC0RA_1LG1LD_1LA0LF_1LD0LC_1RA0LE_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LA_1RG1RD_1RA0RF_1RD0RC_1LA0RE_1LC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3458_04 : ~halts (TM_from_str "1RB1RE_1LC0RB_1LE1LD_1LA0LG_1RF0LF_0LB0RA_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LB_1RE1RD_1RA0RG_1LF0RF_0RB0LA_0RB---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3458_05 : ~halts (TM_from_str "1RB1RE_1LC0RD_0RA0LD_1LB0LD_1LG1RF_0RC---_0LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LD_0LA0RD_1RB0RD_1RG1LF_0LC---_0RA0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3458_06 : ~halts (TM_from_str "1RB1RE_1LC0RD_0RA0LD_1LB0LD_1RG1RF_0RC---_0LD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LD_0LA0RD_1RB0RD_1LG1LF_0LC---_0RD1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3458_07 : ~halts (TM_from_str "1RB1RE_1LC0RF_1LD1LB_0RA0LG_1LF1RE_---1RD_0LD1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LF_1RD1RB_0LA0RG_1RF1LE_---1LD_0RD1RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3458_08 : ~halts (TM_from_str "1RB1RE_1LC0RG_0RA0LD_0LB1LF_1RF---_0RC0LB_0LD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LG_0LA0RD_0RB1RF_1LF---_0LC0RB_0RD1LB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3458_09 : ~halts (TM_from_str "1RB1RE_1LC0RG_0RA0LD_1LB0LG_1RB1RF_0RC---_1RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LG_0LA0RD_1RB0RG_1LB1LF_0LC---_1LD0RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3458_10 : ~halts (TM_from_str "1RB1RE_1LC1LA_0RD0LB_1RB1RE_1LB0RF_0RG1RD_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RA_0LD0RB_1LB1LE_1RB0LF_0LG1LD_---1RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3458_11 : ~halts (TM_from_str "1RB1RE_1LC1LB_0RD0LB_1RG1RA_1RF0RC_0RB1RE_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RB_0LD0RB_1LG1LA_1LF0LC_0LB1LE_---0LF") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3458_12 : ~halts (TM_from_str "1RB1RE_1LC1RA_1LF1LD_1LA1LG_---0RB_1LD1LF_0LG0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LA_1RF1RD_1RA1RG_---0LB_1RD1RF_0RG0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3458_13 : ~halts (TM_from_str "1RB1RE_1LC1RE_1LD0LC_1LE1LF_1RA0RB_0LG0LD_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LE_1RD0RC_1RE1RF_1LA0LB_0RG0RD_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3458_14 : ~halts (TM_from_str "1RB1RE_1RC0RA_1LD1RE_1LF0LC_1LE0LB_0LG1RD_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0LA_1RD1LE_1RF0RC_1RE0RB_0RG1LD_1RB---") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3458_15 : ~halts (TM_from_str "1RB1RE_1RC0RD_0LD0LC_1LA1RD_---1RF_1RG0RA_1LC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0LD_0RD0RC_1RA1LD_---1LF_1LG0LA_1RC1RG") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3458_16 : ~halts (TM_from_str "1RB1RE_1RC1LD_1RD0RG_0RE1LB_1LF1RA_1RD0LF_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC1RD_1LD0LG_0LE1RB_1RF1LA_1LD0RF_---0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3458_17 : ~halts (TM_from_str "1RB1RE_1RC1RB_1LD0LD_1RE1LC_0RB1RF_---0RG_0RD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC1LB_1RD0RD_1LE1RC_0LB1LF_---0LG_0LD1LA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3458_18 : ~halts (TM_from_str "1RB1RE_1RC1RG_1LD1RA_1LF0LE_0LF0LD_0RC0RD_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC1LG_1RD1LA_1RF0RE_0RF0RD_0LC0LD_0RD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3458_19 : ~halts (TM_from_str "1RB1RF_0LC0LD_1RE1LD_1LA1LB_0RA0RE_1RA1RG_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC0RD_1LE1RD_1RA1RB_0LA0LE_1LA1LG_1RE---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3458_20 : ~halts (TM_from_str "1RB1RF_0LC0RA_1LD1LC_0RE0LF_0LB1RE_1RB1LG_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC0LA_1RD1RC_0LE0RF_0RB1LE_1LB1RG_---0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3458_21 : ~halts (TM_from_str "1RB1RF_0LC0RD_1RE1LD_1LC0LC_0RA1RB_0RG0LC_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC0LD_1LE1RD_1RC0RC_0LA1LB_0LG0RC_---1LE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3458_22 : ~halts (TM_from_str "1RB1RF_0LC1LB_1LD1LB_1LE1LF_1RA1RF_1LG0RE_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC1RB_1RD1RB_1RE1RF_1LA1LF_1RG0LE_---1RC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3458_23 : ~halts (TM_from_str "1RB1RF_0LC1LB_1LF0LD_1LE1LG_0LC0RG_1RA1LE_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC1RB_1RF0RD_1RE1RG_0RC0LG_1LA1RE_---0LB") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3458_24 : ~halts (TM_from_str "1RB1RF_0LC1LE_0RF1LD_0RE0LB_1LD1RA_0RG---_1RD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC1RE_0LF1RD_0LE0RB_1RD1LA_0LG---_1LD1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
