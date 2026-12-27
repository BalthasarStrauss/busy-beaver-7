(* CTL7D_3981.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3981) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3981_00 : ~halts (TM_from_str "1RB---_0LC0LB_0RE0LD_1LB0RA_1RF1RB_0RG1RC_1RD0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0RB_0LE0RD_1RB0LA_1LF1LB_0LG1LC_1LD0LD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3981_01 : ~halts (TM_from_str "1RB---_0LC0LD_1RE0LD_0LC1LB_1RF0RC_1RG1RE_1LD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0RD_1LE0RD_0RC1RB_1LF0LC_1LG1LE_1RD1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3981_02 : ~halts (TM_from_str "1RB---_0LC0RB_1RD1LD_0RE0LF_1LB1RA_0LG0LD_1RD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LB_1LD1RD_0LE0RF_1RB1LA_0RG0RD_1LD0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3981_03 : ~halts (TM_from_str "1RB---_0LC0RC_0RD1LD_0LE1RE_1LF0RA_1RG0LG_1LB1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LC_0LD1RD_0RE1LE_1RF0LA_1LG0RG_1RB1LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3981_04 : ~halts (TM_from_str "1RB---_0LC0RE_0LE0RD_1LC0RA_1LF0LC_1LG0RF_1RC1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LE_0RE0LD_1RC0LA_1RF0RC_1RG0LF_1LC1LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3981_05 : ~halts (TM_from_str "1RB---_0LC0RE_1LD1LC_0LE0LB_0RA1LF_0RG0RA_0LA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LE_1RD1RC_0RE0RB_0LA1RF_0LG0LA_0RA1LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3981_06 : ~halts (TM_from_str "1RB---_0LC0RF_1RG0RD_1LE1RC_1LF1LF_0LC0LE_1LD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LF_1LG0LD_1RE1LC_1RF1RF_0RC0RE_1RD1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3981_07 : ~halts (TM_from_str "1RB---_0LC1LB_1RD0LD_0RE1LF_1LA0RB_0LA0LG_0LF0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1RB_1LD0RD_0LE1RF_1RA0LB_0RA0RG_0RF0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3981_08 : ~halts (TM_from_str "1RB---_0LC1LC_1RD1LB_0RE1RF_1LC0RB_0RG0LB_1RE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1RC_1LD1RB_0LE1LF_1RC0LB_0LG0RB_1LE0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3981_09 : ~halts (TM_from_str "1RB---_0LC1RC_0LD0RD_0RE1LG_1LF1RE_1RD0LG_1RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1LC_0RD0LD_0LE1RG_1RF1LE_1LD0RG_1LA0RF") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3981_10 : ~halts (TM_from_str "1RB---_0LC1RF_1RE0LD_1LC0LC_1LB0RC_1RC1RG_1LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1LF_1LE0RD_1RC0RC_1RB0LC_1LC1LG_1RD0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3981_11 : ~halts (TM_from_str "1RB---_0RC0LA_0LD1RG_1RC1LE_1LB0RF_1RE0LG_1LF0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RA_0RD1LG_1LC1RE_1RB0LF_1LE0RG_1RF0LC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3981_12 : ~halts (TM_from_str "1RB---_0RC0LB_1LD1RD_1LE1RF_1LB1LE_0RA1RG_0RB1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RB_1RD1LD_1RE1LF_1RB1RE_0LA1LG_0LB1LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3981_13 : ~halts (TM_from_str "1RB---_0RC0LC_1LD0LG_1RE0LC_1RF0RD_1LD0RA_1LC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RC_1RD0RG_1LE0RC_1LF0LD_1RD0LA_1RC0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3981_14 : ~halts (TM_from_str "1RB---_0RC0LC_1LD1RG_1LE1RD_1RA0LF_1LB0LE_1RB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RC_1RD1LG_1RE1LD_1LA0RF_1RB0RE_1LB0LG") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3981_15 : ~halts (TM_from_str "1RB---_0RC0LE_1LD1LF_0LE0LE_1LB0LD_1RG0RA_0RE0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RE_1RD1RF_0RE0RE_1RB0RD_1LG0LA_0LE0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3981_16 : ~halts (TM_from_str "1RB---_0RC0LG_1LD1RB_0LE1RF_0LF0LE_0LG0LC_1RG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RG_1RD1LB_0RE1LF_0RF0RE_0RG0RC_1LG0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3981_17 : ~halts (TM_from_str "1RB---_0RC0RA_1LD1RG_0LE0LD_1RF0LC_1LC0LB_0RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LA_1RD1LG_0RE0RD_1LF0RC_1RC0RB_0LA1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3981_18 : ~halts (TM_from_str "1RB---_0RC0RE_1RD0RE_0LE1RG_1RF0RF_1LD0LG_1RA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LE_1LD0LE_0RE1LG_1LF0LF_1RD0RG_1LA1RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3981_19 : ~halts (TM_from_str "1RB---_0RC0RF_1LD0LF_0LE0RG_1RD1LB_1LE0LD_1RG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LF_1RD0RF_0RE0LG_1LD1RB_1RE0RD_1LG0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3981_20 : ~halts (TM_from_str "1RB---_0RC0RG_1LD1RF_1RE0LD_1LF1RC_0LG0LF_1LA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LG_1RD1LF_1LE0RD_1RF1LC_0RG0RF_1RA1LA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3981_21 : ~halts (TM_from_str "1RB---_0RC0RG_1RD0LE_1LC1RA_0RF0LE_0LD0RG_0RF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LG_1LD0RE_1RC1LA_0LF0RE_0RD0LG_0LF0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3981_22 : ~halts (TM_from_str "1RB---_0RC1LC_1RD1RE_1LB0LD_1RF1RG_0LF0RA_0RB1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RC_1LD1LE_1RB0RD_1LF1LG_0RF0LA_0LB1RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3981_23 : ~halts (TM_from_str "1RB---_0RC1LE_1RD1RA_1LB0RE_0LB1RF_0LC0LG_0LB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RE_1LD1LA_1RB0LE_0RB1LF_0RC0RG_0RB0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3981_24 : ~halts (TM_from_str "1RB---_0RC1LF_1RD1RA_1RE0RC_1LB0LE_1RE0LG_1LF1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RF_1LD1LA_1LE0LC_1RB0RE_1LE0RG_1RF1RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
