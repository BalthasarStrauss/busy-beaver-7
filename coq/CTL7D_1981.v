(* CTL7D_1981.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1981) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1981_00 : ~halts (TM_from_str "1RB---_0RC1LE_0RD1RG_1RE0RA_1LF0LB_1RG0LE_1RD0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RE_0LD1LG_1LE0LA_1RF0RB_1LG0RE_1LD0LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1981_01 : ~halts (TM_from_str "1RB---_0RC1LE_1LD1RD_1RE1RD_0RA0LF_0LE1LG_1LC1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RE_1RD1LD_1LE1LD_0LA0RF_0RE1RG_1RC1RF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1981_02 : ~halts (TM_from_str "1RB---_0RC1RA_1LD1RF_0LE1LE_0LF0LD_1RG0RC_1RB1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LA_1RD1LF_0RE1RE_0RF0RD_1LG0LC_1LB1LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1981_03 : ~halts (TM_from_str "1RB---_0RC1RA_1RD0LF_1RE1RB_1LC0LG_0LB0LE_1RC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LA_1LD0RF_1LE1LB_1RC0RG_0RB0RE_1LC1RG") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1981_04 : ~halts (TM_from_str "1RB---_0RC1RB_1RD0LC_1LE1RF_1LC1LE_1RA0RG_1LG0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LB_1LD0RC_1RE1LF_1RC1RE_1LA0LG_1RG0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1981_05 : ~halts (TM_from_str "1RB---_0RC1RD_0RD1LE_1LE0LE_1RF0LD_1RG0RE_1LD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LD_0LD1RE_1RE0RE_1LF0RD_1LG0LE_1RD1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1981_06 : ~halts (TM_from_str "1RB---_0RC1RD_1RD0LF_1RE0RC_1LF0RG_1LC0LC_1RB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LD_1LD0RF_1LE0LC_1RF0LG_1RC0RC_1LB0LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1981_07 : ~halts (TM_from_str "1RB---_0RC1RG_1RD1RA_1LE0RD_0RB0LF_0LE0LG_1RB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LG_1LD1LA_1RE0LD_0LB0RF_0RE0RG_1LB0RB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1981_08 : ~halts (TM_from_str "1RB---_1LB0RC_0RE0LD_1LC0LF_1RF1LA_1LD0RG_1RD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RB0LC_0LE0RD_1RC0RF_1LF1RA_1RD0LG_1LD0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1981_09 : ~halts (TM_from_str "1RB---_1LB0RC_0RE0RD_1RC0LF_1RF0LG_1LE0RA_1LD1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RB0LC_0LE0LD_1LC0RF_1LF0RG_1RE0LA_1RD1LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1981_10 : ~halts (TM_from_str "1RB---_1LB1LC_1LD0LC_0RE0LF_0RB1RE_0LA0LG_0RF0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RB1RC_1RD0RC_0LE0RF_0LB1LE_0RA0RG_0LF0LD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1981_11 : ~halts (TM_from_str "1RB---_1LC0LC_0LE0LD_1LC1LB_1RF0RA_1RG0RE_1RC1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RC_0RE0RD_1RC1RB_1LF0LA_1LG0LE_1LC1LE") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1981_12 : ~halts (TM_from_str "1RB---_1LC0LC_1RD0LB_1RF0RE_1LE1RD_1LB0RG_0RE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RC_1LD0RB_1LF0LE_1RE1LD_1RB0LG_0LE0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1981_13 : ~halts (TM_from_str "1RB---_1LC0LD_0RD0LB_0RE1RE_0LF1RG_1LB1RC_0RB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RD_0LD0RB_0LE1LE_0RF1LG_1RB1LC_0LB0LA") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1981_14 : ~halts (TM_from_str "1RB---_1LC0LD_1LD1LB_1RE0LC_1RF0RD_0RA1RG_1LB1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RD_1RD1RB_1LE0RC_1LF0LD_0LA1LG_1RB1LD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1981_15 : ~halts (TM_from_str "1RB---_1LC0LE_1LD0LC_1LA0LG_0LG0RF_1RE1RF_1LB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RE_1RD0RC_1RA0RG_0RG0LF_1LE1LF_1RB0LG") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1981_16 : ~halts (TM_from_str "1RB---_1LC0LE_1RG0LD_1LE1LD_0LF0RB_1RC0RA_1RF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RE_1LG0RD_1RE1RD_0RF0LB_1LC0LA_1LF0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1981_17 : ~halts (TM_from_str "1RB---_1LC0LF_0RD0LB_0RE1RE_0LF1RG_1LB1RC_0RB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RF_0LD0RB_0LE1LE_0RF1LG_1RB1LC_0LB0LA") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1981_18 : ~halts (TM_from_str "1RB---_1LC0LF_1LE1LD_0LC1LC_1RF0LA_0RG1RF_0LC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RF_1RE1RD_0RC1RC_1LF0RA_0LG1LF_0RC1LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1981_19 : ~halts (TM_from_str "1RB---_1LC0LF_1LE1LD_1LB0RG_1RF0LA_0LD0RD_1RC1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RF_1RE1RD_1RB0LG_1LF0RA_0RD0LD_1LC1LF") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1981_20 : ~halts (TM_from_str "1RB---_1LC0RB_0RC0LD_1RA1LE_1RE0LF_1LA0LG_0LE1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LB_0LC0RD_1LA1RE_1LE0RF_1RA0RG_0RE1LB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1981_21 : ~halts (TM_from_str "1RB---_1LC0RB_1RF1LD_0RD0LE_1RC0LC_1RA0RG_0LB1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LB_1LF1RD_0LD0RE_1LC0RC_1LA0LG_0RB1LE") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1981_22 : ~halts (TM_from_str "1RB---_1LC0RE_1LD0LB_1RB1RF_0RD0RA_0LG0LF_1RB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LE_1RD0RB_1LB1LF_0LD0LA_0RG0RF_1LB1RA") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1981_23 : ~halts (TM_from_str "1RB---_1LC0RF_0LD0LC_0LE0LF_1LF1RA_1RG0RF_1LC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_0RD0RC_0RE0RF_1RF1LA_1LG0LF_1RC0LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1981_24 : ~halts (TM_from_str "1RB---_1LC0RF_1LG0RD_1RA1RE_0LB1RC_1LB0LD_0RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_1RG0LD_1LA1LE_0RB1LC_1RB0RD_0LE0RE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
