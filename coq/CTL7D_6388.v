(* CTL7D_6388.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6388) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6388_00 : ~halts (TM_from_str "1RB---_0LC0RF_1LD1RD_0RB0LE_1LF1LA_1RB0LG_0LD1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LF_1RD1LD_0LB0RE_1RF1RA_1LB0RG_0RD1RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6388_01 : ~halts (TM_from_str "1RB---_0RC0LC_1LA0RD_1LE1LB_0RF0LG_1RD1RF_0LB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RC_1RA0LD_1RE1RB_0LF0RG_1LD1LF_0RB0RE") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6388_02 : ~halts (TM_from_str "1RB---_0RC0LE_0RD0LF_1LE1RD_1LA1LC_1RB1LG_0RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RE_0LD0RF_1RE1LD_1RA1RC_1LB1RG_0LD0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6388_03 : ~halts (TM_from_str "1RB---_0RC0RB_1LD0RF_1LE0RB_0LC1LA_1RG0LD_0LB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LB_1RD0LF_1RE0LB_0RC1RA_1LG0RD_0RB1LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6388_04 : ~halts (TM_from_str "1RB---_0RC1RC_0RD0RC_1LE1LD_1LF0RA_1LG0RC_0LE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LC_0LD0LC_1RE1RD_1RF0LA_1RG0LC_0RE0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6388_05 : ~halts (TM_from_str "1RB---_0RC1RD_1LD1RB_0LE0LG_0RB1LF_0LD0LA_0LB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LD_1RD1LB_0RE0RG_0LB1RF_0RD0RA_0RB0LE") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6388_06 : ~halts (TM_from_str "1RB---_1LB1RC_1RD0RC_1LD1LE_0LF1LF_0LG0LA_0LB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RB1LC_1LD0LC_1RD1RE_0RF1RF_0RG0RA_0RB0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6388_07 : ~halts (TM_from_str "1RB---_1LB1RC_1RD0RC_1LD1LE_0LF1LF_0LG0LA_1RD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RB1LC_1LD0LC_1RD1RE_0RF1RF_0RG0RA_1LD0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6388_08 : ~halts (TM_from_str "1RB---_1LC0LD_0RD1LA_1LA0RE_1LF1RE_0LG1LB_1RC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RD_0LD1RA_1RA0LE_1RF1LE_0RG1RB_1LC1RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6388_09 : ~halts (TM_from_str "1RB---_1LC0RD_0LE1LA_0RB0RD_1LF0RG_0LC0RD_1RG0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LD_0RE1RA_0LB0LD_1RF0LG_0RC0LD_1LG0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6388_10 : ~halts (TM_from_str "1RB---_1RC0LF_1LD1LE_0RG0RC_0LE1RA_1LF0RC_0RB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RF_1RD1RE_0LG0LC_0RE1LA_1RF0LC_0LB0LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6388_11 : ~halts (TM_from_str "1RB---_1RC1LG_1RD0RC_1LE0RC_1LA1LF_0LF1LB_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RG_1LD0LC_1RE0LC_1RA1RF_0RF1RB_1RD1LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6388_12 : ~halts (TM_from_str "1RB0LA_0RC1LD_0RD0RC_0RE1LA_1LF0RG_0LF1LD_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1RD_0LD0LC_0LE1RA_1RF0LG_0RF1RD_1LD---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6388_13 : ~halts (TM_from_str "1RB0LB_1LC0RB_0LD1RD_0RA1LE_0LC1LF_1LA0LG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LB_0RD1LD_0LA1RE_0RC1RF_1RA0RG_0LC---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6388_14 : ~halts (TM_from_str "1RB0LB_1LC1RD_0LC1RA_1RE0RF_1LF---_0RG0RD_0RB1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LD_0RC1LA_1LE0LF_1RF---_0LG0LD_0LB1RE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6388_15 : ~halts (TM_from_str "1RB0LC_0RC1RB_1LD0RG_0LE1LF_---1RC_1LA1RE_1LD1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1LB_1RD0LG_0RE1RF_---1LC_1RA1LE_1RD1LC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6388_16 : ~halts (TM_from_str "1RB0LC_1LC0RB_0RA0LD_1LE1LE_1RB0LF_0LC1LG_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LB_0LA0RD_1RE1RE_1LB0RF_0RC1RG_1RB---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6388_17 : ~halts (TM_from_str "1RB0LC_1LC1RF_0RG0LD_1LE---_1LF1LG_1LA0RA_0RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LF_0LG0RD_1RE---_1RF1RG_1RA0LA_0LA0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6388_18 : ~halts (TM_from_str "1RB0LC_1RC1RB_1RD0LE_1LE1RA_---1LF_0LG1LA_0RG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LB_1LD0RE_1RE1LA_---1RF_0RG1RA_0LG0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6388_19 : ~halts (TM_from_str "1RB0LD_0LC1LB_0RD0LB_0RE1RD_1RF1LC_1LB1RG_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC1RB_0LD0RB_0LE1LD_1LF1RC_1RB1LG_---1LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6388_20 : ~halts (TM_from_str "1RB0LD_1RC1RA_1LA0RC_1RF0LE_0LF1LD_1LC0RG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LA_1RA0LC_1LF0RE_0RF1RD_1RC0LG_0LD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6388_21 : ~halts (TM_from_str "1RB0LE_0LC0LD_1LE1RD_0RC0RA_1LF---_1RG1LG_0LB1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC0RD_1RE1LD_0LC0LA_1RF---_1LG1RG_0RB1LC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6388_22 : ~halts (TM_from_str "1RB0LE_0LC0RA_1LC1RD_0RB1LA_1LF---_0RD1LG_0LF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC0LA_1RC1LD_0LB1RA_1RF---_0LD1RG_0RF0RB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6388_23 : ~halts (TM_from_str "1RB0LE_0RC0LC_1RD1RA_1LA0RG_1LF1RC_---1LD_1LE1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0RC_1LD1LA_1RA0LG_1RF1LC_---1RD_1RE1LD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6388_24 : ~halts (TM_from_str "1RB0LE_0RC0LF_0LD1RF_1LA0RB_0RB0LA_0RD1RG_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0RF_0RD1LF_1RA0LB_0LB0RA_0LD1LG_1RE---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
