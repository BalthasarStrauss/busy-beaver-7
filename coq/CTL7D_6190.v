(* CTL7D_6190.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6190) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6190_00 : ~halts (TM_from_str "1RB---_0LC0LE_0RD1LD_0RE0LG_1LF1RE_1LA1LD_1RC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0RE_0LD1RD_0LE0RG_1RF1LE_1RA1RD_1LC1RB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6190_01 : ~halts (TM_from_str "1RB---_0RC0RF_0RD1LG_1LE1LA_0LE1RC_1RG0RB_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LF_0LD1RG_1RE1RA_0RE1LC_1LG0LB_1RB---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6190_02 : ~halts (TM_from_str "1RB---_0RC1LF_1RD0LG_0LD1LE_0LB0RC_0LG0LA_0RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RF_1LD0RG_0RD1RE_0RB0LC_0RG0RA_0LA0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6190_03 : ~halts (TM_from_str "1RB---_0RC1RC_0RD0RC_1LE1LB_0LF0RA_1LG1LB_0LE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LC_0LD0LC_1RE1RB_0RF0LA_1RG1RB_0RE0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6190_04 : ~halts (TM_from_str "1RB---_0RC1RD_1LA0LE_1LC0RC_0RB1LF_1LE0LG_1RD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LD_1RA0RE_1RC0LC_0LB1RF_1RE0RG_1LD0RC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6190_05 : ~halts (TM_from_str "1RB---_0RC1RE_0LD0RA_1LB0LF_0LC1LD_1LG1LE_1RB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LE_0RD0LA_1RB0RF_0RC1RD_1RG1RE_1LB0LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6190_06 : ~halts (TM_from_str "1RB---_1LB1LC_1LD0RF_1RE1LG_1RF0LC_1RB1RC_0LE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RB1RC_1RD0LF_1LE1RG_1LF0RC_1LB1LC_0RE0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6190_07 : ~halts (TM_from_str "1RB---_1LC0RB_1RD1LA_1LE0RD_1LF1RC_1LG1RD_0LE1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LB_1LD1RA_1RE0LD_1RF1LC_1RG1LD_0RE1RB") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6190_08 : ~halts (TM_from_str "1RB---_1LC0RE_1RE1LD_0LB0LD_1RF0RA_1LG0LC_0RC0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LE_1LE1RD_0RB0RD_1LF0LA_1RG0RC_0LC0LG") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6190_09 : ~halts (TM_from_str "1RB---_1LC1LF_1LE1RD_1LB0RD_0LB0LF_0RA1RG_0LE1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RF_1RE1LD_1RB0LD_0RB0RF_0LA1LG_0RE1LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6190_10 : ~halts (TM_from_str "1RB---_1LC1RA_1LB1RD_1RE0RC_1LF1RF_0RG0LF_0LE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LA_1RB1LD_1LE0LC_1RF1LF_0LG0RF_0RE0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6190_11 : ~halts (TM_from_str "1RB---_1LC1RA_1LC1RD_1RE0RC_1LF1RF_0RG0LF_0LE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LA_1RC1LD_1LE0LC_1RF1LF_0LG0RF_0RE0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6190_12 : ~halts (TM_from_str "1RB---_1RC0RA_0LC1LD_1RA0LE_1LF0RA_1RD0LG_0LD1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LA_0RC1RD_1LA0RE_1RF0LA_1LD0RG_0RD1RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6190_13 : ~halts (TM_from_str "1RB---_1RC0RB_1LC1LD_1LF0RE_1RA1LA_0LG0RB_0LD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LB_1RC1RD_1RF0LE_1LA1RA_0RG0LB_0RD0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6190_14 : ~halts (TM_from_str "1RB---_1RC0RC_0RD0RC_1LE0RC_0LF1LA_1LG0RA_0LE0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LC_0LD0LC_1RE0LC_0RF1RA_1RG0LA_0RE0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6190_15 : ~halts (TM_from_str "1RB---_1RC0RC_1LD0RF_0LD0LE_1RA0RB_0RC0RG_1LG0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LC_1RD0LF_0RD0RE_1LA0LB_0LC0LG_1RG0LE") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6190_16 : ~halts (TM_from_str "1RB---_1RC0RF_0RD0RC_1RE0LG_1LF1RA_1RG0LE_1LG1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LF_0LD0LC_1LE0RG_1RF1LA_1LG0RE_1RG1RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6190_17 : ~halts (TM_from_str "1RB0LB_0LC0RG_0RC1RD_1LE1RF_---1LF_1LA0RG_1LD1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC0LG_0LC1LD_1RE1LF_---1RF_1RA0LG_1RD1LF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6190_18 : ~halts (TM_from_str "1RB0LB_0LC1RB_---0RD_1RE1RD_1LF1LC_0LA0LG_0RE0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC1LB_---0LD_1LE1LD_1RF1RC_0RA0RG_0LE0RF") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6190_19 : ~halts (TM_from_str "1RB0LB_1LC1LF_0RB0LD_1LE0RC_1LB---_0RG0LA_0RD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1RF_0LB0RD_1RE0LC_1RB---_0LG0RA_0LD1LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6190_20 : ~halts (TM_from_str "1RB0LB_1LC1RE_1LF0LD_1RA1RD_1RC---_0RA0RG_1LB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LE_1RF0RD_1LA1LD_1LC---_0LA0LG_1RB0LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6190_21 : ~halts (TM_from_str "1RB0LB_1RC0RF_1LD1RA_0LE0LD_1LA1RF_0RA0RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0LF_1RD1LA_0RE0RD_1RA1LF_0LA0LG_0LA---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6190_22 : ~halts (TM_from_str "1RB0LB_1RC1RG_1LD1LF_1RB0LE_0LC1LF_0LA0RB_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1LG_1RD1RF_1LB0RE_0RC1RF_0RA0LB_0LD---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6190_23 : ~halts (TM_from_str "1RB0LC_0RC1RB_0RD0RE_0LE---_1LF1RC_0LG1LG_1LA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1LB_0LD0LE_0RE---_1RF1LC_0RG1RG_1RA1LE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6190_24 : ~halts (TM_from_str "1RB0LC_1LA0RC_0RD0RB_1RE0LE_1LE1LF_1RD0LG_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LC_0LD0LB_1LE0RE_1RE1RF_1LD0RG_1RB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
