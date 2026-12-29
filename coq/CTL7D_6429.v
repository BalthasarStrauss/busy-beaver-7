(* CTL7D_6429.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6429) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6429_00 : ~halts (TM_from_str "1RB---_0LC0LD_0RG1LA_1RC1LE_0RF1LB_1LD1RF_1LE0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0RD_0LG1RA_1LC1RE_0LF1RB_1RD1LF_1RE0LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6429_01 : ~halts (TM_from_str "1RB---_0RC0LC_1LA0RD_1RE1RD_1LF1LC_0LB0LG_0RE0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RC_1RA0LD_1LE1LD_1RF1RC_0RB0RG_0LE0RF") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6429_02 : ~halts (TM_from_str "1RB---_0RC0LE_0LD0RA_1LB1LG_1LF0RE_1RC0LC_0RB1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RE_0RD0LA_1RB1RG_1RF0LE_1LC0RC_0LB1LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6429_03 : ~halts (TM_from_str "1RB---_0RC0LF_0LD1RF_1LE0RG_1LF0LA_0LD0RG_0RB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RF_0RD1LF_1RE0LG_1RF0RA_0RD0LG_0LB1LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6429_04 : ~halts (TM_from_str "1RB---_0RC0RB_1LD1LE_0LD1RA_1RC1LF_0LG1LB_1LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LB_1RD1RE_0RD1LA_1LC1RF_0RG1RB_1RA0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6429_05 : ~halts (TM_from_str "1RB---_0RC0RF_0RD1LF_1LE---_0LE1RA_1RG0RB_1LB1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LF_0LD1RF_1RE---_0RE1LA_1LG0LB_1RB1RC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6429_06 : ~halts (TM_from_str "1RB---_0RC1RE_1LD1RA_0LE1RB_1LG1LF_0RD0RB_0LD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LE_1RD1LA_0RE1LB_1RG1RF_0LD0LB_0RD0RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6429_07 : ~halts (TM_from_str "1RB---_1LB1RC_1RD0LB_1LE1RG_0RG0LF_0LE0LD_0RC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RB1LC_1LD0RB_1RE1LG_0LG0RF_0RE0RD_0LC0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6429_08 : ~halts (TM_from_str "1RB---_1LC0RD_0RB1LA_1LF1RE_0RC0LB_0LG0LF_1LB1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LD_0LB1RA_1RF1LE_0LC0RB_0RG0RF_1RB1LD") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6429_09 : ~halts (TM_from_str "1RB---_1LC1LF_0LC1RD_0RE0RD_0RB0LG_0LA1RC_1LG1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RF_0RC1LD_0LE0LD_0LB0RG_0RA1LC_1RG1RB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6429_10 : ~halts (TM_from_str "1RB---_1RC0LD_0LD0RB_1LF0RE_0RC1RB_0LG0RC_1LD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RD_0RD0LB_1RF0LE_0LC1LB_0RG0LC_1RD0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6429_11 : ~halts (TM_from_str "1RB---_1RC0RF_1LC0LD_0LB0LE_1RA1RE_1RG1RA_0RC1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LF_1RC0RD_0RB0RE_1LA1LE_1LG1LA_0LC1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6429_12 : ~halts (TM_from_str "1RB---_1RC1LB_1LD0RC_1LE0RB_0LD0LF_0LG0LA_0RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RB_1RD0LC_1RE0LB_0RD0RF_0RG0RA_0LA1LE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6429_13 : ~halts (TM_from_str "1RB0LB_0RC1LF_0RD0RB_1LE---_0LE1RA_0LG0LC_1RD1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1RF_0LD0LB_1RE---_0RE1LA_0RG0RC_1LD1RF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6429_14 : ~halts (TM_from_str "1RB0LC_1LA0RF_0LD0RA_1LE1RA_1RF0LG_1LD1RF_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LF_0RD0LA_1RE1LA_1LF0RG_1RD1LF_1RB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6429_15 : ~halts (TM_from_str "1RB0LC_1LA0RG_0LD---_0RD1RE_1LF1RB_0RE1LB_1LC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LG_0RD---_0LD1LE_1RF1LB_0LE1RB_1RC0RF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6429_16 : ~halts (TM_from_str "1RB0LD_1LC0RG_1LA1RA_---0LE_0LF1RF_0RC1LB_1LE0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LG_1RA1LA_---0RE_0RF1LF_0LC1RB_1RE0LE") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6429_17 : ~halts (TM_from_str "1RB0LD_1RC0LG_1LA1RD_0LD1RE_1RF---_0RB0RF_1LG1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0RG_1RA1LD_0RD1LE_1LF---_0LB0LF_1RG1RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6429_18 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LD---_0LD1RB_0RF0RE_0RC0LG_1LG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LE_1RD---_0RD1LB_0LF0LE_0LC0RG_1RG0RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6429_19 : ~halts (TM_from_str "1RB0LE_1RC---_0LD0RF_0RB1LE_1LA1LF_0LA0RG_1LF1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC---_0RD0LF_0LB1RE_1RA1RF_0RA0LG_1RF1RC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6429_20 : ~halts (TM_from_str "1RB0LE_1RC---_1LD0RC_1LF0LA_0RB1LB_1LG0RA_0LD1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC---_1RD0LC_1RF0RA_0LB1RB_1RG0LA_0RD1LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6429_21 : ~halts (TM_from_str "1RB0LE_1RC0RA_1LD0RA_1RB1LE_1LF0LC_1LG0LD_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LA_1RD0LA_1LB1RE_1RF0RC_1RG0RD_1RC---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6429_22 : ~halts (TM_from_str "1RB0LF_0LB1RC_1LC1LD_1LA0RE_1LC1RD_0LG---_0RG1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RB1LC_1RC1RD_1RA0LE_1RC1LD_0RG---_0LG1LE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6429_23 : ~halts (TM_from_str "1RB0LF_0RC0RF_0RD0RC_1RE0LG_1LA---_0LF0RA_1LG0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LF_0LD0LC_1LE0RG_1RA---_0RF0LA_1RG0RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6429_24 : ~halts (TM_from_str "1RB0LF_0RC1LA_0RD0RB_1LE---_0LE1LF_1RG0RE_0LB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1RA_0LD0LB_1RE---_0RE1RF_1LG0LE_0RB0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
