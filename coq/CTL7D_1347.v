(* CTL7D_1347.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1347) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1347_00 : ~halts (TM_from_str "1RB1LF_1LC0LG_---1LD_1RE1LB_1LA0LF_0LG0RG_1RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0RG_---1RD_1LE1RB_1RA0RF_0RG0LG_1LD0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1347_01 : ~halts (TM_from_str "1RB1LF_1LC0RD_1LA1LA_---1RE_0RB0RA_1RD0LG_0RB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LD_1RA1RA_---1LE_0LB0LA_1LD0RG_0LB0RA") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1347_02 : ~halts (TM_from_str "1RB1LF_1LC0RE_---1LD_0LE0LC_1RE0RA_1LA0LG_0RE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LE_---1RD_0RE0RC_1LE0LA_1RA0RG_0LE0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1347_03 : ~halts (TM_from_str "1RB1LF_1LC0RE_1LD1RC_0LG1LE_1RC1LA_---0LD_0LA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LE_1RD1LC_0RG1RE_1LC1RA_---0RD_0RA0LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1347_04 : ~halts (TM_from_str "1RB1LF_1LC1RA_1RD0LC_1LE0RB_0LB0LE_1RA0RG_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LA_1LD0RC_1RE0LB_0RB0RE_1LA0LG_---1LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1347_05 : ~halts (TM_from_str "1RB1LF_1LC1RC_1LE0LD_0RA0LG_1LF1LE_1RD0LC_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LC_1RE0RD_0LA0RG_1RF1RE_1LD0RC_---1LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1347_06 : ~halts (TM_from_str "1RB1LF_1LC1RD_0RA1LA_0RG1RE_1RB0RB_0LA0LE_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LD_0LA1RA_0LG1LE_1LB0LB_0RA0RE_---0RB") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1347_07 : ~halts (TM_from_str "1RB1LF_1LC1RD_1LA0LC_0RE---_1LA1RE_1LE1LG_0LE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LD_1RA0RC_0LE---_1RA1LE_1RE1RG_0RE0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1347_08 : ~halts (TM_from_str "1RB1LF_1RC0LE_1RD0RG_1RE1RB_1LA1LB_1RB1RB_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0RE_1LD0LG_1LE1LB_1RA1RB_1LB1LB_0LB---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1347_09 : ~halts (TM_from_str "1RB1LF_1RC0LF_1RD0RA_1RE1LG_0LA0LG_0RC1LE_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0RF_1LD0LA_1LE1RG_0RA0RG_0LC1RE_---1RA") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1347_10 : ~halts (TM_from_str "1RB1LF_1RC0RA_0LD0LE_0RB1LE_0RG1LA_1RC1LC_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LA_0RD0RE_0LB1RE_0LG1RA_1LC1RC_---1LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1347_11 : ~halts (TM_from_str "1RB1LF_1RC0RC_1LD1RA_1LE0LD_0RA0LG_1RA0LF_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LC_1RD1LA_1RE0RD_0LA0RG_1LA0RF_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1347_12 : ~halts (TM_from_str "1RB1LF_1RC1LB_0RD1RC_0LE1RD_1LA1RE_---1LG_0LB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1RB_0LD1LC_0RE1LD_1RA1LE_---1RG_0RB0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1347_13 : ~halts (TM_from_str "1RB1LF_1RC1LC_1RD0RF_1LE0RE_0RC0LA_1LG0LB_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1RC_1LD0LF_1RE0LE_0LC0RA_1RG0RB_0RC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1347_14 : ~halts (TM_from_str "1RB1LF_1RC1LE_0RD0RG_1RE---_1LA1RE_1LB0LA_1LA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1RE_0LD0LG_1LE---_1RA1LE_1RB0RA_1RA0LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1347_15 : ~halts (TM_from_str "1RB1LF_1RC1RC_1LD0LE_0RF1LE_1LD1LC_---1RG_0RF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LC_1RD0RE_0LF1RE_1RD1RC_---1LG_0LF1LA") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1347_16 : ~halts (TM_from_str "1RB1LF_1RC1RD_1RD0LG_1LE0LG_1LF1LE_1RG0LD_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LD_1LD0RG_1RE0RG_1RF1RE_1LG0RD_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1347_17 : ~halts (TM_from_str "1RB1LF_1RC1RF_1RD1RE_1RE0RA_0LA1RG_1LA0LD_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LF_1LD1LE_1LE0LA_0RA1LG_1RA0RD_---1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1347_18 : ~halts (TM_from_str "1RB1LF_1RC1RG_0LD1RD_1RB1LE_---0RA_1LG0RA_1LC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LG_0RD1LD_1LB1RE_---0LA_1RG0LA_1RC0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1347_19 : ~halts (TM_from_str "1RB1LG_0LC---_1RD1LD_0RE1LF_1RA0RC_0LA0LF_1LC1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC---_1LD1RD_0LE1RF_1LA0LC_0RA0RF_1RC1LF") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1347_20 : ~halts (TM_from_str "1RB1LG_0LC0RC_1RF0LD_0RE0LA_1LD1RC_1LD0RD_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC0LC_1LF0RD_0LE0RA_1RD1LC_1RD0LD_0RB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1347_21 : ~halts (TM_from_str "1RB1LG_0RC---_0RD1RB_1RE1RG_1LF0LG_1LD0LC_0LA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC---_0LD1LB_1LE1LG_1RF0RG_1RD0RC_0RA0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1347_22 : ~halts (TM_from_str "1RB1LG_0RC0LA_1RD0LF_1RE1RC_1LF1RB_1LF1LD_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0RA_1LD0RF_1LE1LC_1RF1LB_1RF1RD_---0RB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1347_23 : ~halts (TM_from_str "1RB1LG_0RC0RC_1LD0RF_1LE1LA_1RC0LD_0RA0LA_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0LC_1RD0LF_1RE1RA_1LC0RD_0LA0RA_0RE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1347_24 : ~halts (TM_from_str "1RB1LG_0RC0RC_1LD1RC_0LE1LA_---1LF_1LA0RG_0LF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0LC_1RD1LC_0RE1RA_---1RF_1RA0LG_0RF0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
