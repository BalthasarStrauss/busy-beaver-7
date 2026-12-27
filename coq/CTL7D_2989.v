(* CTL7D_2989.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2989) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2989_00 : ~halts (TM_from_str "1RB---_0RC1LF_1RD0LD_0RE1LG_1LA0LB_0LC1LF_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RF_1LD0RD_0LE1RG_1RA0RB_0RC1RF_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2989_01 : ~halts (TM_from_str "1RB---_0RC1RA_1LD0RG_0LE0LF_0LG0LF_1LA1LD_1RD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LA_1RD0LG_0RE0RF_0RG0RF_1RA1RD_1LD1LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2989_02 : ~halts (TM_from_str "1RB---_0RC1RD_1LD0LE_1LE0LG_1RF0LD_1RG0RE_1LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LD_1RD0RE_1RE0RG_1LF0RD_1LG0LE_1RD0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2989_03 : ~halts (TM_from_str "1RB---_0RC1RG_0LD0LG_1LE0RA_0LF0LE_1RG1RD_0RB1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LG_0RD0RG_1RE0LA_0RF0RE_1LG1LD_0LB1LF") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2989_04 : ~halts (TM_from_str "1RB---_1LB1RC_1RF1RD_1LE0RA_1LF0LF_1RG0LE_1RD0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RB1LC_1LF1LD_1RE0LA_1RF0RF_1LG0RE_1LD0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2989_05 : ~halts (TM_from_str "1RB---_1LB1RC_1RG0RD_1RE0LF_0RB1RA_1LD0LD_0RE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RB1LC_1LG0LD_1LE0RF_0LB1LA_1RD0RD_0LE0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2989_06 : ~halts (TM_from_str "1RB---_1LC0LB_1LD0RB_0RE0LB_1RC1RF_0RG1RG_0RD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RB_1RD0LB_0LE0RB_1LC1LF_0LG1LG_0LD0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2989_07 : ~halts (TM_from_str "1RB---_1LC0LC_1RF0LD_1RE0LB_0RC0RA_0RG0RB_0LA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RC_1LF0RD_1LE0RB_0LC0LA_0LG0LB_0RA1LD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2989_08 : ~halts (TM_from_str "1RB---_1LC0LD_1RE1RD_0LF0RC_1LB1RA_1LG1LD_1RD1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RD_1LE1LD_0RF0LC_1RB1LA_1RG1RD_1LD1RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2989_09 : ~halts (TM_from_str "1RB---_1LC0LE_0RF0RD_0RC1LE_0LF1RF_1LG1RD_1LA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RE_0LF0LD_0LC1RE_0RF1LF_1RG1LD_1RA1RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2989_10 : ~halts (TM_from_str "1RB---_1LC0RA_1LD0LB_0RE0LC_1LD1RF_1RG0RC_1RC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LA_1RD0RB_0LE0RC_1RD1LF_1LG0LC_1LC0LD") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2989_11 : ~halts (TM_from_str "1RB---_1LC0RA_1LD0LB_1RE0LC_1RF0RD_0RG0RE_0LC1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LA_1RD0RB_1LE0RC_1LF0LD_0LG0LE_0RC1RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2989_12 : ~halts (TM_from_str "1RB---_1LC0RB_1RE0LD_0RB1LF_0LF1RB_1RF0LG_1LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LB_1LE0RD_0LB1RF_0RF1LB_1LF0RG_1RA0RE") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2989_13 : ~halts (TM_from_str "1RB---_1LC0RC_1LF0RD_0LG0RE_1LC1LA_0LD1LE_1RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LC_1RF0LD_0RG0LE_1RC1RA_0RD1RE_1LA0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2989_14 : ~halts (TM_from_str "1RB---_1LC0RE_0LD1LB_1RA0LB_1RG1RF_1RG1LD_0RD1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LE_0RD1RB_1LA0RB_1LG1LF_1LG1RD_0LD1LF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2989_15 : ~halts (TM_from_str "1RB---_1LC0RE_1RD0LD_1RA0LC_1LF1RC_0LG---_0LC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LE_1LD0RD_1LA0RC_1RF1LC_0RG---_0RC0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2989_16 : ~halts (TM_from_str "1RB---_1LC0RF_0RG1LD_1LE0LB_0LF0LG_0RA0LF_0LD1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_0LG1RD_1RE0RB_0RF0RG_0LA0RF_0RD1LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2989_17 : ~halts (TM_from_str "1RB---_1LC0RF_1RD0LC_1LE0RB_1RF0LE_0LG1RG_1RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_1LD0RC_1RE0LB_1LF0RE_0RG1LG_1LA0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2989_18 : ~halts (TM_from_str "1RB---_1LC0RF_1RG0LD_1LE1LE_1RF0LB_1RC0RE_1LC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_1LG0RD_1RE1RE_1LF0RB_1LC0LE_1RC1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2989_19 : ~halts (TM_from_str "1RB---_1LC1LB_1RE1LD_1LC0LD_1RA1RF_0RG1RG_1RE0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RB_1LE1RD_1RC0RD_1LA1LF_0LG1LG_1LE0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2989_20 : ~halts (TM_from_str "1RB---_1LC1LD_0RF0LD_1LE0LA_0LB0RB_1RG1RC_0RA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RD_0LF0RD_1RE0RA_0RB0LB_1LG1LC_0LA0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2989_21 : ~halts (TM_from_str "1RB---_1LC1LE_0LD1LC_1RA0LA_0LB0RF_0RC1RG_0RF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RE_0RD1RC_1LA0RA_0RB0LF_0LC1LG_0LF0RB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2989_22 : ~halts (TM_from_str "1RB---_1LC1LE_1RF1LD_1RE0LC_0LC1LB_0RG0LB_0RA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RE_1LF1RD_1LE0RC_0RC1RB_0LG0RB_0LA1LC") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2989_23 : ~halts (TM_from_str "1RB---_1LC1RD_0LD0LC_0LE1LG_1RF1RA_1RE0RB_1RE0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LD_0RD0RC_0RE1RG_1LF1LA_1LE0LB_1LE0LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2989_24 : ~halts (TM_from_str "1RB---_1LC1RE_0LD0LC_1RD1LB_1RF0RB_1RG1LE_1RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LE_0RD0RC_1LD1RB_1LF0LB_1LG1RE_1LA1LE") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
