(* CTL7D_3029.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3029) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3029_00 : ~halts (TM_from_str "1RB---_0LB0RC_1LD1RG_1LE0LE_0LF0LD_1RF0RC_1RA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RB0LC_1RD1LG_1RE0RE_0RF0RD_1LF0LC_1LA1RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3029_01 : ~halts (TM_from_str "1RB---_0LB1LC_1RD1LC_0RG1LE_1RA0LF_1RD0LD_0LE1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RB1RC_1LD1RC_0LG1RE_1LA0RF_1LD0RD_0RE1LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3029_02 : ~halts (TM_from_str "1RB---_0LC0LE_0RE1LD_1RB0LC_1RG1LF_0LE0LA_0RD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0RE_0LE1RD_1LB0RC_1LG1RF_0RE0RA_0LD0LC") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3029_03 : ~halts (TM_from_str "1RB---_0LC0RC_1RE0LD_1LC0LG_1RF0RA_1LC0RB_1LB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LC_1LE0RD_1RC0RG_1LF0LA_1RC0LB_1RB0LG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3029_04 : ~halts (TM_from_str "1RB---_0LC0RC_1RE0LD_1LC1LD_0RG0RF_1RB0RA_0RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LC_1LE0RD_1RC1RD_0LG0LF_1LB0LA_0LA1LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3029_05 : ~halts (TM_from_str "1RB---_0LC1LC_0LE1LD_1LC0RG_0LF0RD_1RG0LC_1RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1RC_0RE1RD_1RC0LG_0RF0LD_1LG0RC_1LA1LD") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3029_06 : ~halts (TM_from_str "1RB---_0LC1LC_1RE1LD_1LB0LB_0RF1RG_0RA0LG_0RC1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1RC_1LE1RD_1RB0RB_0LF1LG_0LA0RG_0LC1LE") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3029_07 : ~halts (TM_from_str "1RB---_0LC1RF_1LD0RB_0LE1LC_1LA1LB_1RD0RG_1LC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1LF_1RD0LB_0RE1RC_1RA1RB_1LD0LG_1RC0RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3029_08 : ~halts (TM_from_str "1RB---_0RC0LF_1RD1LG_0RE0RA_1LF0RB_1LB0LE_1RC1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RF_1LD1RG_0LE0LA_1RF0LB_1RB0RE_1LC1LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3029_09 : ~halts (TM_from_str "1RB---_0RC0LF_1RD1RG_1LE0LG_1RC0RF_0LB0LD_1LF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RF_1LD1LG_1RE0RG_1LC0LF_0RB0RD_1RF1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3029_10 : ~halts (TM_from_str "1RB---_0RC0LG_1LD1RG_0LE0RF_1LF0LB_0LA0LG_1RD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RG_1RD1LG_0RE0LF_1RF0RB_0RA0RG_1LD0LA") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3029_11 : ~halts (TM_from_str "1RB---_0RC0RB_1LD1RF_1LE1LG_0LA1LD_0RB0LD_1RE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LB_1RD1LF_1RE1RG_0RA1RD_0LB0RD_1LE0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3029_12 : ~halts (TM_from_str "1RB---_0RC0RD_1RD0LF_0RE0LE_1RF0RA_1LG1LB_0LC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LD_1LD0RF_0LE0RE_1LF0LA_1RG1RB_0RC0RG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3029_13 : ~halts (TM_from_str "1RB---_0RC0RF_0RD1LG_1RE0RG_1LF0RA_1LG0LE_1RD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LF_0LD1RG_1LE0LG_1RF0LA_1RG0RE_1LD0RF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3029_14 : ~halts (TM_from_str "1RB---_0RC1LG_1RD0LF_0RE1RD_1RF0RC_1LG0RA_1LC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RG_1LD0RF_0LE1LD_1LF0LC_1RG0LA_1RC1RB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3029_15 : ~halts (TM_from_str "1RB---_0RC1RB_1RD0LF_0RE0RF_1LF0RG_1LC0LC_0RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LB_1LD0RF_0LE0LF_1RF0LG_1RC0RC_0LA1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3029_16 : ~halts (TM_from_str "1RB---_0RC1RD_1LA1LF_1RE1RB_0LC1LE_0LG0LF_1RG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LD_1RA1RF_1LE1LB_0RC1RE_0RG0RF_1LG0LB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3029_17 : ~halts (TM_from_str "1RB---_0RC1RE_1LD1RC_0LE0LF_1LF1LD_0LG0LD_1RG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LE_1RD1LC_0RE0RF_1RF1RD_0RG0RD_1LG1LA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3029_18 : ~halts (TM_from_str "1RB---_0RC1RG_0RD0LE_1LE1RA_0LF0LE_1LC0RG_1LE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LG_0LD0RE_1RE1LA_0RF0RE_1RC0LG_1RE0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3029_19 : ~halts (TM_from_str "1RB---_0RC1RG_1LD1RB_1LE0LC_1LA0LF_1LE1LG_0RD1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LG_1RD1LB_1RE0RC_1RA0RF_1RE1RG_0LD1LC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3029_20 : ~halts (TM_from_str "1RB---_1LB1RC_1RD0LD_1LF0RE_1RD1LA_1LE0LG_0LD1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RB1LC_1LD0RD_1RF0LE_1LD1RA_1RE0RG_0RD1RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3029_21 : ~halts (TM_from_str "1RB---_1LC0LA_0RF0LD_1LE0RC_1LB1LD_1RD0LG_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RA_0LF0RD_1RE0LC_1RB1RD_1LD0RG_1LC---") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3029_22 : ~halts (TM_from_str "1RB---_1LC0LC_0LF1RD_1RG1LE_0LB1LB_0RA0LE_0RC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RC_0RF1LD_1LG1RE_0RB1RB_0LA0RE_0LC0LF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3029_23 : ~halts (TM_from_str "1RB---_1LC0LC_0RE0LD_0LB0LC_1LB1RF_1RF0RG_1RC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RC_0LE0RD_0RB0RC_1RB1LF_1LF0LG_1LC0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3029_24 : ~halts (TM_from_str "1RB---_1LC0LC_1RD0LB_1RE0RC_1LB1RF_0RG1LG_1RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RC_1LD0RB_1LE0LC_1RB1LF_0LG1RG_1LA1LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
