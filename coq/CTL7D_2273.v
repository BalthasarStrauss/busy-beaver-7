(* CTL7D_2273.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2273) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2273_00 : ~halts (TM_from_str "1RB---_0LC0LB_0RD1LB_1RE0RE_1LG1RF_1RD1RA_1RG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0RB_0LD1RB_1LE0LE_1RG1LF_1LD1LA_1LG0LC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2273_01 : ~halts (TM_from_str "1RB---_0LC0LF_1RE0LD_0LE0LC_1RF0RG_1LD0RF_1RE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0RF_1LE0RD_0RE0RC_1LF0LG_1RD0LF_1LE1LA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2273_02 : ~halts (TM_from_str "1RB---_0LC0RC_1RE0LD_1LC1LD_0RG0RF_0LG0RF_0RA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LC_1LE0RD_1RC1RD_0LG0LF_0RG0LF_0LA1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2273_03 : ~halts (TM_from_str "1RB---_0LC0RF_1RG1RD_1LE0RB_0LG0LF_0RC0LA_1LF0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LF_1LG1LD_1RE0LB_0RG0RF_0LC0RA_1RF0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2273_04 : ~halts (TM_from_str "1RB---_0LC1LC_1LD1LB_1LE0RG_0RF1RG_1RA1RE_1RC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1RC_1RD1RB_1RE0LG_0LF1LG_1LA1LE_1LC0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2273_05 : ~halts (TM_from_str "1RB---_0LC1RF_0RE1LD_0LB1RG_0RA1RD_1LC1RE_1RC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1LF_0LE1RD_0RB1LG_0LA1LD_1RC1LE_1LC0LD") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2273_06 : ~halts (TM_from_str "1RB---_0LC1RG_1RE0LD_1LC0LC_1RF0RC_1LD0RA_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1LG_1LE0RD_1RC0RC_1LF0LC_1RD0LA_1LC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2273_07 : ~halts (TM_from_str "1RB---_0RC0LB_1RD0LF_0RE1RD_1LE1RF_1RG0LC_1LD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RB_1LD0RF_0LE1LD_1RE1LF_1LG0RC_1RD1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2273_08 : ~halts (TM_from_str "1RB---_0RC0LC_1LD1RF_1RE1LF_0RA1LD_0LG0RB_1LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RC_1RD1LF_1LE1RF_0LA1RD_0RG0LB_1RA0RD") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2273_09 : ~halts (TM_from_str "1RB---_0RC0LC_1RD0RE_0LE1RA_1RG1LF_1LE0RG_1LE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RC_1LD0LE_0RE1LA_1LG1RF_1RE0LG_1RE0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2273_10 : ~halts (TM_from_str "1RB---_0RC0LE_0LD1RF_1LB1RA_0RF0LG_1RD0LF_1LE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RE_0RD1LF_1RB1LA_0LF0RG_1LD0RF_1RE0RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2273_11 : ~halts (TM_from_str "1RB---_0RC0LE_1RD0LE_1RE0RG_0LF0RB_1LC1RF_0RD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RE_1LD0RE_1LE0LG_0RF0LB_1RC1LF_0LD1LA") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2273_12 : ~halts (TM_from_str "1RB---_0RC0LF_0RD0RF_1LD0LE_0LA1RA_0RB0RG_0LF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RF_0LD0LF_1RD0RE_0RA1LA_0LB0LG_0RF0RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2273_13 : ~halts (TM_from_str "1RB---_0RC0LG_1LD1RA_0RE0LC_1LF1RD_1LD0LG_0LC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RG_1RD1LA_0LE0RC_1RF1LD_1RD0RG_0RC0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2273_14 : ~halts (TM_from_str "1RB---_0RC0LG_1RD0LA_1LE0RA_0LF0LD_0RB1RA_0LF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RG_1LD0RA_1RE0LA_0RF0RD_0LB1LA_0RF1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2273_15 : ~halts (TM_from_str "1RB---_0RC0RA_1RD0LD_1LE0RB_1LG0LF_1LC1RE_1RD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LA_1LD0RD_1RE0LB_1RG0RF_1RC1LE_1LD0LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2273_16 : ~halts (TM_from_str "1RB---_0RC0RB_1LD0RF_1LE1LA_0LA1LD_1RE0LG_1LG0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LB_1RD0LF_1RE1RA_0RA1RD_1LE0RG_1RG0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2273_17 : ~halts (TM_from_str "1RB---_0RC0RB_1LD1RF_1LE1LG_0LA1LD_0RB0LD_1LG0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LB_1RD1LF_1RE1RG_0RA1RD_0LB0RD_1RG0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2273_18 : ~halts (TM_from_str "1RB---_0RC0RB_1RD0RG_1LE1RG_1LF0LE_1RG0LF_1RD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LB_1LD0LG_1RE1LG_1RF0RE_1LG0RF_1LD1LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2273_19 : ~halts (TM_from_str "1RB---_0RC0RC_1LD0LG_1RE0LC_1RF0RD_1LD0RA_1LC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LC_1RD0RG_1LE0RC_1LF0LD_1RD0LA_1RC0RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2273_20 : ~halts (TM_from_str "1RB---_0RC0RE_0LD0RF_1LE0RG_0LG1RF_0RD0LF_0RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LE_0RD0LF_1RE0LG_0RG1LF_0LD0RF_0LA0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2273_21 : ~halts (TM_from_str "1RB---_0RC0RE_1LD1LE_1LE0LE_1RG0LF_1RA0LD_1RG0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LE_1RD1RE_1RE0RE_1LG0RF_1LA0RD_1LG0LF") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2273_22 : ~halts (TM_from_str "1RB---_0RC0RF_1RD1RC_1LE1RA_1RD0LF_0RG0LE_0LD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LF_1LD1LC_1RE1LA_1LD0RF_0LG0RE_0RD0RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2273_23 : ~halts (TM_from_str "1RB---_0RC1LE_1LD0RF_1RE1RD_0RA0LF_0LE1LG_1RD1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RE_1RD0LF_1LE1LD_0LA0RF_0RE1RG_1LD1RF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2273_24 : ~halts (TM_from_str "1RB---_0RC1RA_1RD0LF_1RE1RB_1RF1RC_1LC0LG_0LF1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LA_1LD0RF_1LE1LB_1LF1LC_1RC0RG_0RF1RF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
