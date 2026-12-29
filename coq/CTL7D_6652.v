(* CTL7D_6652.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6652) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6652_00 : ~halts (TM_from_str "1RB---_0LB1RC_1RD1RF_0RE0RA_1LF1RF_0LG0RE_1RC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RB1LC_1LD1LF_0LE0LA_1RF1LF_0RG0LE_1LC0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6652_01 : ~halts (TM_from_str "1RB---_0LC0RF_1LD0LD_0RE1LC_1LA1RG_1RC1RB_1RE1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LF_1RD0RD_0LE1RC_1RA1LG_1LC1LB_1LE1LD") (RWL_mod_FAR 40000 20000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6652_02 : ~halts (TM_from_str "1RB---_0LC1LB_1LD1LB_0RE1RG_0RF1RD_1RG0LE_0RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1RB_1RD1RB_0LE1LG_0LF1LD_1LG0RE_0LA1LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6652_03 : ~halts (TM_from_str "1RB---_0LC1RF_1LD1LB_0RE0LB_1RG0RA_0RB0RD_0LC1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1LF_1RD1RB_0LE0RB_1LG0LA_0LB0LD_0RC1RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 3)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6652_04 : ~halts (TM_from_str "1RB---_0LC1RG_1LD1LB_0RE0LB_1LB1LF_0RF0RA_0RB0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1LG_1RD1RB_0LE0RB_1RB1RF_0LF0LA_0LB0LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 3)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6652_05 : ~halts (TM_from_str "1RB---_0RC0RE_0LD0LF_1LE0LD_0RF0LD_0LG1RA_1RD0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LE_0RD0RF_1RE0RD_0LF0RD_0RG1LA_1LD0LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6652_06 : ~halts (TM_from_str "1RB---_0RC0RE_0LD1LG_1LE0LD_0RF0LD_1LC1RA_1LG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LE_0RD1RG_1RE0RD_0LF0RD_1RC1LA_1RG0LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6652_07 : ~halts (TM_from_str "1RB---_0RC0RE_0LD1LG_1LE1LF_1RD0LD_0RE0RG_1RE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LE_0RD1RG_1RE1RF_1LD0RD_0LE0LG_1LE1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6652_08 : ~halts (TM_from_str "1RB---_0RC0RF_1LD1LC_0RE0RB_1LF0LE_0RG0LE_1LB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LF_1RD1RC_0LE0LB_1RF0RE_0LG0RE_1RB1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6652_09 : ~halts (TM_from_str "1RB---_0RC0RG_0LD1RA_1RC1RE_1LD1LF_0RF0LE_0LA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LG_0RD1LA_1LC1LE_1RD1RF_0LF0RE_0RA0LB") (CPS_LRU_FAR 20000 10000 2 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6652_10 : ~halts (TM_from_str "1RB---_0RC0RG_0RD1RD_0RE1LD_1RF0LF_1LE1LB_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LG_0LD1LD_0LE1RD_1LF0RF_1RE1RB_1LA0RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6652_11 : ~halts (TM_from_str "1RB---_0RC1RD_1LC1RB_0RG0LE_1LB1LF_1LB0LE_1LE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LD_1RC1LB_0LG0RE_1RB1RF_1RB0RE_1RE0LA") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6652_12 : ~halts (TM_from_str "1RB---_0RC1RE_1LC0LD_0RA1LF_0RG0LD_0LD0LF_1LF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LE_1RC0RD_0LA1RF_0LG0RD_0RD0RF_1RF0LA") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6652_13 : ~halts (TM_from_str "1RB---_1LC1RF_0LD0LB_0LE0LB_1RE1LC_0RG1RD_1RD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_0RD0RB_0RE0RB_1LE1RC_0LG1LD_1LD0LA") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6652_14 : ~halts (TM_from_str "1RB---_1RC0RA_1RD0RE_1LC0LG_1RG0LF_1LE0LG_1LE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LA_1LD0LE_1RC0RG_1LG0RF_1RE0RG_1RE0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6652_15 : ~halts (TM_from_str "1RB---_1RC0RE_0LD0LF_1RA1LE_1RF0LF_1LE0LG_1LE0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LE_0RD0RF_1LA1RE_1LF0RF_1RE0RG_1RE0LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6652_16 : ~halts (TM_from_str "1RB---_1RC1RD_1LB0LF_0RG0LE_0RA1LC_0LE0RA_1LC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LD_1RB0RF_0LG0RE_0LA1RC_0RE0LA_1RC0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6652_17 : ~halts (TM_from_str "1RB---_1RC1RD_1LB0LG_0RG0LE_---1LF_1LB0LC_1LF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LD_1RB0RG_0LG0RE_---1RF_1RB0RC_1RF0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6652_18 : ~halts (TM_from_str "1RB---_1RC1RG_0LD0LF_0RE1LE_1LB0LC_1LE0RA_0RF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LG_0RD0RF_0LE1RE_1RB0RC_1RE0LA_0LF0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6652_19 : ~halts (TM_from_str "1RB---_1RC1RG_0RD0RA_1LE1RE_0LF0RD_1RG0LE_1RC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LG_0LD0LA_1RE1LE_0RF0LD_1LG0RE_1LC0RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6652_20 : ~halts (TM_from_str "1RB0LA_1LC1RD_---1LA_1RG0RE_0RF0RG_0RD1RC_1LA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1LD_---1RA_1LG0LE_0LF0LG_0LD1LC_1RA0LG") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6652_21 : ~halts (TM_from_str "1RB0LA_1RC0RD_1LD0LD_1LA0RE_1RF0LD_1RG---_1RD1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LD_1RD0RD_1RA0LE_1LF0RD_1LG---_1LD1RB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6652_22 : ~halts (TM_from_str "1RB0LB_0LC0RG_0RD1LC_1RE0LE_0LF---_0RD1RA_1RF1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC0LG_0LD1RC_1LE0RE_0RF---_0LD1LA_1LF1RA") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6652_23 : ~halts (TM_from_str "1RB0LB_0LC0RG_0RE0LD_1LC1RF_0RF1RA_1LC---_1RE1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC0LG_0LE0RD_1RC1LF_0LF1LA_1RC---_1LE1RA") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6652_24 : ~halts (TM_from_str "1RB0LB_0LC1LD_0RD1LC_0RE1LB_0RF1RE_1RG1RA_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC1RD_0LD1RC_0LE1RB_0LF1LE_1LG1LA_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
