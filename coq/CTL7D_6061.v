(* CTL7D_6061.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6061) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6061_00 : ~halts (TM_from_str "1RB---_1LC1RD_0RB0LC_1RE1LD_0LE1RF_1RA1LG_1RC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LD_0LB0RC_1LE1RD_0RE1LF_1LA1RG_1LC0RG") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6061_01 : ~halts (TM_from_str "1RB---_1LC1RF_0RA0LD_0LE1LG_0RC1LB_1LD1RB_0LC0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_0LA0RD_0RE1RG_0LC1RB_1RD1LB_0RC0LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6061_02 : ~halts (TM_from_str "1RB---_1LC1RF_1LB0LD_0LE1LF_0RF1LE_1RG0RC_1RB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_1RB0RD_0RE1RF_0LF1RE_1LG0LC_1LB0LA") (RWL_mod_FAR 40000 20000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6061_03 : ~halts (TM_from_str "1RB---_1RC0LD_1LD1RB_1RG0LE_0RE1LF_0LA0LB_0RG0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RD_1RD1LB_1LG0RE_0LE1RF_0RA0RB_0LG0LF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6061_04 : ~halts (TM_from_str "1RB---_1RC0LG_0RD1RB_1LE1LD_0LF0RG_1LA0LD_0RC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RG_0LD1LB_1RE1RD_0RF0LG_1RA0RD_0LC1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6061_05 : ~halts (TM_from_str "1RB---_1RC0LG_1LD0RF_0RC0LE_0RD1LF_0LA0LB_1RD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RG_1RD0LF_0LC0RE_0LD1RF_0RA0RB_1LD0RE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6061_06 : ~halts (TM_from_str "1RB---_1RC0RA_1LD1RG_0RG0LE_1LD1LF_0LE0LD_1RC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LA_1RD1LG_0LG0RE_1RD1RF_0RE0RD_1LC1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6061_07 : ~halts (TM_from_str "1RB---_1RC0RC_1LD1RB_0LC0LE_0RG1LF_1LG0LD_1LA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LC_1RD1LB_0RC0RE_0LG1RF_1RG0RD_1RA1RB") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6061_08 : ~halts (TM_from_str "1RB---_1RC0RF_1LD0LE_1LG0LC_0RE0RF_1LC1RF_1LA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LF_1RD0RE_1RG0RC_0LE0LF_1RC1LF_1RA1LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6061_09 : ~halts (TM_from_str "1RB---_1RC0RF_1LD0RE_1RG0LE_0RG0LF_1LD1RA_0LF0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LF_1RD0LE_1LG0RE_0LG0RF_1RD1LA_0RF0LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6061_10 : ~halts (TM_from_str "1RB---_1RC0RG_1LD0RF_---0LE_0LE1RB_1LA0RB_1LG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_1RD0LF_---0RE_0RE1LB_1RA0LB_1RG0LC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6061_11 : ~halts (TM_from_str "1RB---_1RC0RG_1LD1LA_0LD1RE_0RC0RF_1LF0RB_0LB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_1RD1RA_0RD1LE_0LC0LF_1RF0LB_0RB0LE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6061_12 : ~halts (TM_from_str "1RB---_1RC1LC_1LD0LD_1LE1RD_1RF0LE_0RG1RA_0LD0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RC_1RD0RD_1RE1LD_1LF0RE_0LG1LA_0RD0LF") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6061_13 : ~halts (TM_from_str "1RB---_1RC1LD_1LB0RD_0RG0LE_0LF1LD_0LD1RA_0RA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RD_1RB0LD_0LG0RE_0RF1RD_0RD1LA_0LA1LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6061_14 : ~halts (TM_from_str "1RB---_1RC1LE_0RD0LE_0RE0RD_1LF1LG_0LF1RA_1LA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RE_0LD0RE_0LE0LD_1RF1RG_0RF1LA_1RA1RD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6061_15 : ~halts (TM_from_str "1RB---_1RC1LF_0RD0RG_1LE---_0LE1RA_0RC0RB_1LG0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RF_0LD0LG_1RE---_0RE1LA_0LC0LB_1RG0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6061_16 : ~halts (TM_from_str "1RB---_1RC1RA_1RD0RB_1LE0LB_0LF0LE_0RG0LG_0RB0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LA_1LD0LB_1RE0RB_0RF0RE_0LG0RG_0LB0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6061_17 : ~halts (TM_from_str "1RB---_1RC1RB_0LD0LG_0RB0RE_0RF0RA_1LB1RE_0LC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LB_0RD0RG_0LB0LE_0LF0LA_1RB1LE_0RC1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6061_18 : ~halts (TM_from_str "1RB---_1RC1RG_1LD1RD_0RE0LE_1LF0RB_1LD0LG_1RC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LG_1RD1LD_0LE0RE_1RF0LB_1RD0RG_1LC0LA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6061_19 : ~halts (TM_from_str "1RB0LA_0RC0RD_0RD1LG_0RE0RG_1LF---_0LF0RA_1LA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC0LD_0LD1RG_0LE0LG_1RF---_0RF0LA_1RA0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6061_20 : ~halts (TM_from_str "1RB0LA_1LC0RD_1RF1LA_0LF1RE_0RB0RG_1RE1RA_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LD_1LF1RA_0RF1LE_0LB0LG_1LE1LA_---0LB") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6061_21 : ~halts (TM_from_str "1RB0LA_1LC0RE_0LC0LD_1LA1RG_1RF---_1LF0LA_0RG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LE_0RC0RD_1RA1LG_1LF---_1RF0RA_0LG0LB") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6061_22 : ~halts (TM_from_str "1RB0LA_1LC0RF_0LG0LD_1LE0LE_1RE1LB_0RA1RF_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LF_0RG0RD_1RE0RE_1LE1RB_0LA1LF_---0RB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6061_23 : ~halts (TM_from_str "1RB0LA_1LC1RF_1LG1LD_0LE0RB_0RF0LC_1LA0RD_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1LF_1RG1RD_0RE0LB_0LF0RC_1RA0LD_1RE---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6061_24 : ~halts (TM_from_str "1RB0LA_1RC0RE_0RD0LB_1LE0RC_0LF0RG_1RA1LA_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LE_0LD0RB_1RE0LC_0RF0LG_1LA1RA_0LC---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
