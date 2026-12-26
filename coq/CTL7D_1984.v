(* CTL7D_1984.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1984) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1984_00 : ~halts (TM_from_str "1RB---_1RC1LF_0RD0LD_1LE0RB_0LB0LG_0LD1LG_0LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RF_0LD0RD_1RE0LB_0RB0RG_0RD1RG_0RD0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1984_01 : ~halts (TM_from_str "1RB---_1RC1LG_0LD1LC_1RE0LE_0RG0LF_1LA0RF_1LB0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RG_0RD1RC_1LE0RE_0LG0RF_1RA0LF_1RB0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1984_02 : ~halts (TM_from_str "1RB---_1RC1LG_1LD0RA_0LG1RE_0RC1RF_1LB0RD_1RF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RG_1RD0LA_0RG1LE_0LC1LF_1RB0LD_1LF0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1984_03 : ~halts (TM_from_str "1RB---_1RC1LG_1RD0RG_1RE0LD_0LF0RE_0LA1LB_1RE1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RG_1LD0LG_1LE0RD_0RF0LE_0RA1RB_1LE1RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1984_04 : ~halts (TM_from_str "1RB---_1RC1LG_1RD1RA_0RE0LB_1RF1RC_1LD1RE_1RD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RG_1LD1LA_0LE0RB_1LF1LC_1RD1LE_1LD0RG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1984_05 : ~halts (TM_from_str "1RB---_1RC1RA_0LD0RG_1RA1LE_1LF0LE_1RC0LF_0RC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LA_0RD0LG_1LA1RE_1RF0RE_1LC0RF_0LC0RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1984_06 : ~halts (TM_from_str "1RB---_1RC1RA_0RD0LD_0RE0LG_1RF1RD_1LD0LB_0LF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LA_0LD0RD_0LE0RG_1LF1LD_1RD0RB_0RF0RD") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1984_07 : ~halts (TM_from_str "1RB---_1RC1RA_1LD1RB_0LF0LE_0LC1LF_1RG0LD_0RF1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LA_1RD1LB_0RF0RE_0RC1RF_1LG0RD_0LF1LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1984_08 : ~halts (TM_from_str "1RB---_1RC1RA_1RD0LF_1RE0RB_1LF0RF_0RG0LC_0LB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LA_1LD0RF_1LE0LB_1RF0LF_0LG0RC_0RB1RA") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1984_09 : ~halts (TM_from_str "1RB---_1RC1RB_1LD0LG_0LE0LD_0RF1LC_1RF0RG_1LB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LB_1RD0RG_0RE0RD_0LF1RC_1LF0LG_1RB0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1984_10 : ~halts (TM_from_str "1RB---_1RC1RB_1LD0RG_1RF0LE_0RC0LD_1RB0LB_1RF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LB_1RD0LG_1LF0RE_0LC0RD_1LB0RB_1LF1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1984_11 : ~halts (TM_from_str "1RB---_1RC1RC_1LD0LD_1RE0LC_1LB0RF_1RG0RA_0RC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LC_1RD0RD_1LE0RC_1RB0LF_1LG0LA_0LC0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1984_12 : ~halts (TM_from_str "1RB---_1RC1RD_1LD0LE_1LG0LC_0LF0RA_0LC1LC_1LA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LD_1RD0RE_1RG0RC_0RF0LA_0RC1RC_1RA1RD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1984_13 : ~halts (TM_from_str "1RB---_1RC1RE_0LD1LC_0RA0LC_1RA0RF_1LC1RG_1RB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LE_0RD1RC_0LA0RC_1LA0LF_1RC1LG_1LB1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1984_14 : ~halts (TM_from_str "1RB---_1RC1RE_1LD1LB_0LE0LC_0RF0LD_1RG1RA_1RE0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LE_1RD1RB_0RE0RC_0LF0RD_1LG1LA_1LE0LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1984_15 : ~halts (TM_from_str "1RB---_1RC1RE_1LD1RA_1RE0LD_1LF0RC_0LG0LF_0LC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LE_1RD1LA_1LE0RD_1RF0LC_0RG0RF_0RC0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1984_16 : ~halts (TM_from_str "1RB---_1RC1RF_0LD0RA_0LE1LD_1LB1LD_0RG0LF_0RB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LF_0RD0LA_0RE1RD_1RB1RD_0LG0RF_0LB1LG") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1984_17 : ~halts (TM_from_str "1RB---_1RC1RF_0RD1LC_1RE0LG_0RF1RA_1LB0LE_1LD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LF_0LD1RC_1LE0RG_0LF1LA_1RB0RE_1RD0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1984_18 : ~halts (TM_from_str "1RB---_1RC1RF_1LD0RC_0LF1LE_1LB0LA_0RB0LG_0LF1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LF_1RD0LC_0RF1RE_1RB0RA_0LB0RG_0RF1RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1984_19 : ~halts (TM_from_str "1RB---_1RC1RG_1LD0RC_0LF1LE_1LB0LA_0RB0LD_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LG_1RD0LC_0RF1RE_1RB0RA_0LB0RD_---0RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1984_20 : ~halts (TM_from_str "1RB---_1RC1RG_1RD0RB_0RE0LC_1RF1LB_1LG1RA_1LE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LG_1LD0LB_0LE0RC_1LF1RB_1RG1LA_1RE0RG") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1984_21 : ~halts (TM_from_str "1RB0LA_0LC0RE_1LD1LC_1LA0LB_1RD1RF_0RG0RE_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0RC0LE_1RD1RC_1RA0RB_1LD1LF_0LG0LE_1LB---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1984_22 : ~halts (TM_from_str "1RB0LA_0LC1RD_1LA1LB_0LE1RC_1LC0RF_1RG---_0RE1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0RC1LD_1RA1RB_0RE1LC_1RC0LF_1LG---_0LE1LD") (RWL_mod_FAR 20000 10000 2 3200 2 3 3 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1984_23 : ~halts (TM_from_str "1RB0LA_0RC0RE_1LD1RC_1LA0LC_---1RF_1RG1RF_0LG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC0LE_1RD1LC_1RA0RC_---1LF_1LG1LF_0RG0LA") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1984_24 : ~halts (TM_from_str "1RB0LA_0RC1LA_1RD0RA_1LE1RG_0LF1LD_1LA0RF_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1RA_1LD0LA_1RE1LG_0RF1RD_1RA0LF_---1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
