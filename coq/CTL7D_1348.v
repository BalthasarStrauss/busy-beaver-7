(* CTL7D_1348.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1348) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1348_00 : ~halts (TM_from_str "1RB1LG_0RC0RF_1LC0LD_1LE0LA_1LA1RE_---1RB_1LG1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0LF_1RC0RD_1RE0RA_1RA1LE_---1LB_1RG1RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1348_01 : ~halts (TM_from_str "1RB1LG_0RC0RF_1RD1RA_1LE0LA_0LA0LD_1LE---_1RG0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0LF_1LD1LA_1RE0RA_0RA0RD_1RE---_1LG0LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1348_02 : ~halts (TM_from_str "1RB1LG_0RC1LD_1LA0LD_1RE0RD_0LF0RA_---1LG_0LC1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1RD_1RA0RD_1LE0LD_0RF0LA_---1RG_0RC1RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1348_03 : ~halts (TM_from_str "1RB1LG_0RC1RB_1LD0LF_0LE0LA_0LF1LE_0RA0LD_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1LB_1RD0RF_0RE0RA_0RF1RE_0LA0RD_---0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1348_04 : ~halts (TM_from_str "1RB1LG_1LC---_1LD1RC_1RE0LD_1LF1LD_1RG0LE_1RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC---_1RD1LC_1LE0RD_1RF1RD_1LG0RE_1LA0LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1348_05 : ~halts (TM_from_str "1RB1LG_1LC0LB_0LA0LD_1RE0LC_0RF0LF_0LG0RD_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0RB_0RA0RD_1LE0RC_0LF0RF_0RG0LD_1RB---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1348_06 : ~halts (TM_from_str "1RB1LG_1LC0LD_---0LD_1RE0LE_1RF1LB_1LA0LG_0LD0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0RD_---0RD_1LE0RE_1LF1RB_1RA0RG_0RD0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1348_07 : ~halts (TM_from_str "1RB1LG_1LC0LE_---1RD_1RF1LB_1RD0LD_1LA0LG_0LE0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0RE_---1LD_1LF1RB_1LD0RD_1RA0RG_0RE0LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1348_08 : ~halts (TM_from_str "1RB1LG_1LC0RA_1LA0LD_1LE1RE_1LF0LB_1LC1LE_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LA_1RA0RD_1RE1LE_1RF0RB_1RC1RE_0LD---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1348_09 : ~halts (TM_from_str "1RB1LG_1LC0RA_1LE1LD_0LB---_1LF1LE_0LG0LF_1RG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LA_1RE1RD_0RB---_1RF1RE_0RG0RF_1LG0LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1348_10 : ~halts (TM_from_str "1RB1LG_1LC0RC_1RB1RD_1RB1LE_0LF1LD_1RA0LA_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LC_1LB1LD_1LB1RE_0RF1RD_1LA0RA_---0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1348_11 : ~halts (TM_from_str "1RB1LG_1LC1LB_1LD0LB_1RE---_0RA1RF_0RB1RG_0RG1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1RB_1RD0RB_1LE---_0LA1LF_0LB1LG_0LG1LE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1348_12 : ~halts (TM_from_str "1RB1LG_1LC1LE_1LD0LC_1LA0LB_---0RF_0RD1RA_1RF1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1RE_1RD0RC_1RA0RB_---0LF_0LD1LA_1LF1LE") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1348_13 : ~halts (TM_from_str "1RB1LG_1LC1RF_1RD1LB_0RA1LE_0RC1RE_---0LC_0LA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LF_1LD1RB_0LA1RE_0LC1LE_---0RC_0RA1RA") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1348_14 : ~halts (TM_from_str "1RB1LG_1RC---_0RD1RD_1LE0RF_1LF0LA_0LB0LA_1LF1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC---_0LD1LD_1RE0LF_1RF0RA_0RB0RA_1RF1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1348_15 : ~halts (TM_from_str "1RB1LG_1RC0RF_1LD0RE_1LA0LC_1RB1LC_1LC1RB_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0LF_1RD0LE_1RA0RC_1LB1RC_1RC1LB_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1348_16 : ~halts (TM_from_str "1RB1LG_1RC1LF_0RD1RD_1LE0RE_0LB0LA_---1RE_1LE1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1RF_0LD1LD_1RE0LE_0RB0RA_---1LE_1RE1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1348_17 : ~halts (TM_from_str "1RB1LG_1RC1RB_1LD0LA_1LE0LE_1RA0RF_0LC0LF_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1LB_1RD0RA_1RE0RE_1LA0LF_0RC0RF_---0LB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1348_18 : ~halts (TM_from_str "1RB1LG_1RC1RF_1LD1LE_1LA0LC_1LC0RD_1LB1RA_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1LF_1RD1RE_1RA0RC_1RC0LD_1RB1LA_---0LF") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1348_19 : ~halts (TM_from_str "1RB1RA_0LC1RD_1LF1LD_1LE0RG_0LB0RA_0RA1LC_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RC1LD_1RF1RD_1RE0LG_0RB0LA_0LA1RC_---1RB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1348_20 : ~halts (TM_from_str "1RB1RA_0RC1RE_0RD---_1LA1LG_1LF0LF_1LG1LF_0RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC1LE_0LD---_1RA1RG_1RF0RF_1RG1RF_0LA0RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1348_21 : ~halts (TM_from_str "1RB1RA_0RC1RG_1RD0LE_1LC0RE_1LC0LF_1RA1LE_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC1LG_1LD0RE_1RC0LE_1RC0RF_1LA1RE_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1348_22 : ~halts (TM_from_str "1RB1RA_1LC0LC_1RD1LB_0RA1RE_0RA0RF_0RG1RD_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0RC_1LD1RB_0LA1LE_0LA0LF_0LG1LD_---1RB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1348_23 : ~halts (TM_from_str "1RB1RA_1LC0LE_---0LD_1RE0LG_0LE0RF_1RA0LC_1LD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0RE_---0RD_1LE0RG_0RE0LF_1LA0RC_1RD0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1348_24 : ~halts (TM_from_str "1RB1RA_1LC0LE_---0LD_1RE0LG_1RE0RF_1RA0LC_1LD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0RE_---0RD_1LE0RG_1LE0LF_1LA0RC_1RD0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
