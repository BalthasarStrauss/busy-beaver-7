(* CTL7D_2388.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2388) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2388_00 : ~halts (TM_from_str "1RB1LC_0RC0RE_1LD1LA_1RE0RA_0RF0LC_---1RG_0RC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC0LE_1RD1RA_1LE0LA_0LF0RC_---1LG_0LC1LG") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2388_01 : ~halts (TM_from_str "1RB1LC_0RC1LG_1LD1RF_0RA1LE_1LB---_0RG0RF_0LE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC1RG_1RD1LF_0LA1RE_1RB---_0LG0LF_0RE0RC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2388_02 : ~halts (TM_from_str "1RB1LC_1LA0LD_1LB0LE_1LG1RE_0RF0RB_0RA1RD_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0RD_1RB0RE_1RG1LE_0LF0LB_0LA1LD_---0LA") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2388_03 : ~halts (TM_from_str "1RB1LC_1LA0RF_1RD0LD_1LF0LE_1LG1LA_0RE1RD_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LF_1LD0RD_1RF0RE_1RG1RA_0LE1LD_1RB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2388_04 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LA0LF_0RE1RD_1RC---_0LA1LG_0RG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RA0RF_0LE1LD_1LC---_0RA1RG_0LG0LC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2388_05 : ~halts (TM_from_str "1RB1LC_1LA1RD_1LA0LA_0RF0RE_1LA1RB_0LA1RG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LD_1RA0RA_0LF0LE_1RA1LB_0RA1LG_0LE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2388_06 : ~halts (TM_from_str "1RB1LC_1RC---_1LD0LD_1LE0LA_1RF0RG_1RA1RD_1RD1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC---_1RD0RD_1RE0RA_1LF0LG_1LA1LD_1LD1LE") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2388_07 : ~halts (TM_from_str "1RB1LC_1RC---_1RD0LG_0RE1LG_1RF0LC_1LA0RA_1RF1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC---_1LD0RG_0LE1RG_1LF0RC_1RA0LA_1LF1RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2388_08 : ~halts (TM_from_str "1RB1LC_1RC0LC_1RD0LF_1RE0LD_1LA0RF_1RG0LC_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0RC_1LD0RF_1LE0RD_1RA0LF_1LG0RC_0LB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2388_09 : ~halts (TM_from_str "1RB1LC_1RC1RF_1RD1LE_1LE0RA_1LC1LF_0RG0LC_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1LF_1LD1RE_1RE0LA_1RC1RF_0LG0RC_---0LC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2388_10 : ~halts (TM_from_str "1RB1LD_0LB0RC_0LD1RG_1RE0LG_1RF---_1LA0RD_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RB0LC_0RD1LG_1LE0RG_1LF---_1RA0LD_1LA0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2388_11 : ~halts (TM_from_str "1RB1LD_0LB1LC_1RA0RE_---0LE_1RF0LF_1RG1LD_1LB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RB1RC_1LA0LE_---0RE_1LF0RF_1LG1RD_1RB0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2388_12 : ~halts (TM_from_str "1RB1LD_0LC0RF_0RD1RC_1LE1LA_1RF0RA_0RG0LD_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC0LF_0LD1LC_1RE1RA_1LF0LA_0LG0RD_---1LC") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2388_13 : ~halts (TM_from_str "1RB1LD_0LC1RG_1RA1LC_---1LE_0LF0LA_0RA1LE_1LD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC1LG_1LA1RC_---1RE_0RF0RA_0LA1RE_1RD0LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2388_14 : ~halts (TM_from_str "1RB1LD_0RC1RF_1LC0RD_1RF0LE_1LF1LG_0LA1RB_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LF_1RC0LD_1LF0RE_1RF1RG_0RA1LB_1RB---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2388_15 : ~halts (TM_from_str "1RB1LD_1LC0RD_0LA1RB_1LE1LG_0LF0LE_1RF1LC_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LD_0RA1LB_1RE1RG_0RF0RE_1LF1RC_0LC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2388_16 : ~halts (TM_from_str "1RB1LD_1LC1LD_---0RB_0LE0RE_1RF0LF_1RG1LC_1LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1RD_---0LB_0RE0LE_1LF0RF_1LG1RC_1RA0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2388_17 : ~halts (TM_from_str "1RB1LD_1LC1RD_1LA0LB_1LG1RE_0LF0RB_1LA1LE_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LD_1RA0RB_1RG1LE_0RF0LB_1RA1RE_---1RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2388_18 : ~halts (TM_from_str "1RB1LD_1LC1RD_1LD1LC_1RE0LF_0RE0RA_1LB0LG_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LD_1RD1RC_1LE0RF_0LE0LA_1RB0RG_---1RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2388_19 : ~halts (TM_from_str "1RB1LD_1LC1RE_1RG1RD_1LA0LA_0RC1LF_0RB1RF_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LE_1LG1LD_1RA0RA_0LC1RF_0LB1LF_---0RA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2388_20 : ~halts (TM_from_str "1RB1LD_1LC1RF_1RD0RD_0LE1LD_1RF0LF_0RB1LG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LF_1LD0LD_0RE1RD_1LF0RF_0LB1RG_---0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2388_21 : ~halts (TM_from_str "1RB1LD_1RC0LC_1LD1RG_0LA1LE_0RE1RF_0RA0LB_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RC_1RD1LG_0RA1RE_0LE1LF_0LA0RB_0RE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2388_22 : ~halts (TM_from_str "1RB1LD_1RC0RA_1LB0RE_1LE0LG_1RF0LD_---0RB_1RB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LA_1RB0LE_1RE0RG_1LF0RD_---0LB_1LB0RG") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2388_23 : ~halts (TM_from_str "1RB1LD_1RC0RB_0LA0RG_1RE0LB_1LA0RF_1RD---_0LG0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LB_0RA0LG_1LE0RB_1RA0LF_1LD---_0RG0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2388_24 : ~halts (TM_from_str "1RB1LD_1RC1LA_1RD0RE_1LB0LB_0LG1RF_---0LG_0LC0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1RA_1LD0LE_1RB0RB_0RG1LF_---0RG_0RC0LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
