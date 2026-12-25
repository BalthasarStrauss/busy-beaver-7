(* CTL7D_889.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 889) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_889_00 : ~halts (TM_from_str "1RB1LB_0RC1LA_1RD1RD_1RE0RG_1LF---_0LG0LF_0RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC1RA_1LD1LD_1LE0LG_1RF---_0RG0RF_0LA0RE") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_889_01 : ~halts (TM_from_str "1RB1LB_0RC1LB_1LB1RD_1RE0RG_1LF---_0LG0LF_0RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC1RB_1RB1LD_1LE0LG_1RF---_0RG0RF_0LA0RE") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_889_02 : ~halts (TM_from_str "1RB1LB_0RC1LB_1LD1RE_0RA0LF_1RF0RD_1LG---_0LD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC1RB_1RD1LE_0LA0RF_1LF0LD_1RG---_0RD0RG") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_889_03 : ~halts (TM_from_str "1RB1LB_0RC1LB_1RD1RD_1RE0RG_1LF---_0LG0LF_0RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC1RB_1LD1LD_1LE0LG_1RF---_0RG0RF_0LA0RE") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_889_04 : ~halts (TM_from_str "1RB1LB_0RC1LC_1LB1RD_1RE0RG_1LF---_0LG0LF_0RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC1RC_1RB1LD_1LE0LG_1RF---_0RG0RF_0LA0RE") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_889_05 : ~halts (TM_from_str "1RB1LB_0RC1LC_1LD1RE_0RA0LF_1RF0RD_1LG---_0LD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC1RC_1RD1LE_0LA0RF_1LF0LD_1RG---_0RD0RG") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_889_06 : ~halts (TM_from_str "1RB1LB_0RC1LD_1LA0RG_0LC0LE_1RF0LD_1RF1RA_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC1RD_1RA0LG_0RC0RE_1LF0RD_1LF1LA_---1LD") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_889_07 : ~halts (TM_from_str "1RB1LB_0RC1LE_1RD0LA_1LB1RF_0LC---_1LG0RG_1RF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC1RE_1LD0RA_1RB1LF_0RC---_1RG0LG_1LF0RB") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_889_08 : ~halts (TM_from_str "1RB1LB_0RC1LF_0RD0LA_1LE1RC_1LF---_1LG1LB_1RE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC1RF_0LD0RA_1RE1LC_1RF---_1RG1RB_1LE0RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_889_09 : ~halts (TM_from_str "1RB1LB_0RC1LF_1RD0LA_1LE0RG_---1LF_0LB0LF_1RC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC1RF_1LD0RA_1RE0LG_---1RF_0RB0RF_1LC0LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_889_10 : ~halts (TM_from_str "1RB1LB_0RC1LF_1RD0LD_0RE1LG_1LA0LB_0LC1RA_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC1RF_1LD0RD_0LE1RG_1RA0RB_0RC1LA_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_889_11 : ~halts (TM_from_str "1RB1LB_0RC1LF_1RD0RA_1RE1LG_0LA---_0LD0LF_1LA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC1RF_1LD0LA_1LE1RG_0RA---_0RD0RF_1RA1LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_889_12 : ~halts (TM_from_str "1RB1LB_0RC1LF_1RD0RB_1RE0RD_0LB0LE_1LE1LG_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC1RF_1LD0LB_1LE0LD_0RB0RE_1RE1RG_1RA---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_889_13 : ~halts (TM_from_str "1RB1LB_0RC1LF_1RD1LG_1RE0RD_0LB0LE_1LG1LA_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC1RF_1LD1RG_1LE0LD_0RB0RE_1RG1RA_0RB---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_889_14 : ~halts (TM_from_str "1RB1LB_0RC1LF_1RD1RE_0LA1LD_1RC0LG_---0LA_1RC1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC1RF_1LD1LE_0RA1RD_1LC0RG_---0RA_1LC1RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_889_15 : ~halts (TM_from_str "1RB1LB_0RC1LF_1RD1RE_0LA1LD_1RC0LG_---0RD_1RC1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC1RF_1LD1LE_0RA1RD_1LC0RG_---0LD_1LC1RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_889_16 : ~halts (TM_from_str "1RB1LB_0RC1RC_1RD0LA_1LE0RG_1LF0LD_0RA---_1LD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC1LC_1LD0RA_1RE0LG_1RF0RD_0LA---_1RD0LB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_889_17 : ~halts (TM_from_str "1RB1LB_0RC1RC_1RD0LA_1LE0RG_1LF0LD_0RC---_1LD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC1LC_1LD0RA_1RE0LG_1RF0RD_0LC---_1RD0LB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_889_18 : ~halts (TM_from_str "1RB1LB_0RC1RG_1RD0LF_0RE0LB_1LF---_1LC0LC_1RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC1LG_1LD0RF_0LE0RB_1RF---_1RC0RC_1LA1LG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_889_19 : ~halts (TM_from_str "1RB1LB_0RC1RG_1RD0LF_0RE0LG_1LF---_1LC0LC_1RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC1LG_1LD0RF_0LE0RG_1RF---_1RC0RC_1LA1LG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_889_20 : ~halts (TM_from_str "1RB1LB_0RC1RG_1RD0LF_0RE1RA_1LF---_1LC0LC_1RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC1LG_1LD0RF_0LE1LA_1RF---_1RC0RC_1LA1LG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_889_21 : ~halts (TM_from_str "1RB1LB_0RC1RG_1RD1RC_0LE0RA_1LF1LE_1RA0LF_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC1LG_1LD1LC_0RE0LA_1RF1RE_1LA0RF_---0LD") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_889_22 : ~halts (TM_from_str "1RB1LB_1LA0LC_0LA1LD_0RE0RB_1LF1RE_0RG1RF_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RA0RC_0RA1RD_0LE0LB_1RF1LE_0LG1LF_1LB---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_889_23 : ~halts (TM_from_str "1RB1LB_1LA0LC_0LA1LD_0RE0RB_1RF1RE_0RG1RF_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RA0RC_0RA1RD_0LE0LB_1LF1LE_0LG1LF_1LB---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_889_24 : ~halts (TM_from_str "1RB1LB_1LA0LC_0LG1RD_1LE0LD_1RF0RD_1LA0RE_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RA0RC_0RG1LD_1RE0RD_1LF0LD_1RA0LE_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
