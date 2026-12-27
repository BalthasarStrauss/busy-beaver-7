(* CTL7D_4387.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4387) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4387_00 : ~halts (TM_from_str "1RB---_0LC0LG_1RA1LD_0RE0LD_1LB1RF_1RC1RE_1RD1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0RG_1LA1RD_0LE0RD_1RB1LF_1LC1LE_1LD1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4387_01 : ~halts (TM_from_str "1RB---_0LC0RE_1RF0LD_1LE1LD_1LC1LA_1LE0RG_1LB0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LE_1LF0RD_1RE1RD_1RC1RA_1RE0LG_1RB0LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4387_02 : ~halts (TM_from_str "1RB---_0RC0RB_0LD0RG_1LD0LE_1LF1LA_0LA1LE_1RF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LB_0RD0LG_1RD0RE_1RF1RA_0RA1RE_1LF0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4387_03 : ~halts (TM_from_str "1RB---_0RC0RB_1LD1RF_0LD1LE_0LA0LE_1RF0LG_1RB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LB_1RD1LF_0RD1RE_0RA0RE_1LF0RG_1LB1RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4387_04 : ~halts (TM_from_str "1RB---_0RC0RD_0LD0LA_1RE0LG_0RF0LG_1LC0RB_1LF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LD_0RD0RA_1LE0RG_0LF0RG_1RC0LB_1RF1RG") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4387_05 : ~halts (TM_from_str "1RB---_0RC0RD_1LA0LC_0RE1RG_1LF1LC_0LF1RE_1LB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LD_1RA0RC_0LE1LG_1RF1RC_0RF1LE_1RB0RB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4387_06 : ~halts (TM_from_str "1RB---_0RC0RD_1LD0LA_1RE0LG_0RF0RF_1LC0RB_1LF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LD_1RD0RA_1LE0RG_0LF0LF_1RC0LB_1RF1RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4387_07 : ~halts (TM_from_str "1RB---_0RC0RE_1LD0LA_1RB0LF_1LC0RG_1LE1LF_0LF0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LE_1RD0RA_1LB0RF_1RC0LG_1RE1RF_0RF0LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4387_08 : ~halts (TM_from_str "1RB---_0RC1RA_1RD0RE_1LE1RA_1RF1LF_1RC0LG_0LE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LA_1LD0LE_1RE1LA_1LF1RF_1LC0RG_0RE1RG") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4387_09 : ~halts (TM_from_str "1RB---_1LB1LC_1LD0LA_0RE0LE_0LA1RF_0RG0RF_0LC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RB1RC_1RD0RA_0LE0RE_0RA1LF_0LG0LF_0RC0RB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4387_10 : ~halts (TM_from_str "1RB---_1LC0RD_1LA0LC_0RD0RE_1LF0LC_0LF1LG_1LC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LD_1RA0RC_0LD0LE_1RF0RC_0RF1RG_1RC0RG") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4387_11 : ~halts (TM_from_str "1RB---_1LC0RD_1LA1LA_0RD0RE_1LF0LC_0LF1LG_1LC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LD_1RA1RA_0LD0LE_1RF0RC_0RF1RG_1RC0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4387_12 : ~halts (TM_from_str "1RB---_1RC0LD_0RD0RG_1LE1RF_1LB0LA_1LF1LB_0LG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RD_0LD0LG_1RE1LF_1RB0RA_1RF1RB_0RG0LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4387_13 : ~halts (TM_from_str "1RB---_1RC0LD_0RD0RG_1LE1RF_1RB0LA_1LF1LB_0LG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RD_0LD0LG_1RE1LF_1LB0RA_1RF1RB_0RG0LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4387_14 : ~halts (TM_from_str "1RB---_1RC0LD_1LB0RF_1LE1LD_1LB1LF_1RG0RB_1RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RD_1RB0LF_1RE1RD_1RB1RF_1LG0LB_1LA0LE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4387_15 : ~halts (TM_from_str "1RB---_1RC0LD_1LD0RF_1LE1LD_1LB1LF_1RG0RB_1RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RD_1RD0LF_1RE1RD_1RB1RF_1LG0LB_1LA0LE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4387_16 : ~halts (TM_from_str "1RB---_1RC0LF_0RD0RC_0RE1RA_1LA1RF_1RA1LG_0LB1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RF_0LD0LC_0LE1LA_1RA1LF_1LA1RG_0RB1LB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4387_17 : ~halts (TM_from_str "1RB---_1RC0RE_0RD0RG_1LE1LD_1LF1LA_1RC0LD_0RF0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LE_0LD0LG_1RE1RD_1RF1RA_1LC0RD_0LF0LF") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4387_18 : ~halts (TM_from_str "1RB---_1RC1LC_0RD0LE_1LE0RB_0LF0RE_1LF0LG_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RC_0LD0RE_1RE0LB_0RF0LE_1RF0RG_0RA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4387_19 : ~halts (TM_from_str "1RB---_1RC1RF_0RD0RG_1LE0LD_1LB0LA_1LB1LD_1LB0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LF_0LD0LG_1RE0RD_1RB0RA_1RB1RD_1RB0LB") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4387_20 : ~halts (TM_from_str "1RB---_1RC1RF_0RD0RG_1LE0LD_1LB0LA_1LD1LD_1LB0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LF_0LD0LG_1RE0RD_1RB0RA_1RD1RD_1RB0LB") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4387_21 : ~halts (TM_from_str "1RB0LA_1LC0LE_1LA0RD_---1LE_0LF1LA_1RG---_0RG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RE_1RA0LD_---1RE_0RF1RA_1LG---_0LG0LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4387_22 : ~halts (TM_from_str "1RB0LA_1LC0LF_0LF0LD_1RE---_1RE0RB_0RG1LA_0RG1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RF_0RF0RD_1LE---_1LE0LB_0LG1RA_0LG1RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4387_23 : ~halts (TM_from_str "1RB0LA_1LC0LG_1LA1RD_1RF1LE_---0LD_0RF0RB_0LD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RG_1RA1LD_1LF1RE_---0RD_0LF0LB_0RD1RA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4387_24 : ~halts (TM_from_str "1RB0LA_1LC0LG_1RF0LD_1RE---_0RE0RF_1LB0LG_0LD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RG_1LF0RD_1LE---_0LE0LF_1RB0RG_0RD1RA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
