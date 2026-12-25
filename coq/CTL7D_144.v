(* CTL7D_144.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 144) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_144_00 : ~halts (TM_from_str "1RB1LF_1LC0RD_0LD0LC_1LA1RE_1RA0RB_0RB1LG_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LD_0RD0RC_1RA1LE_1LA0LB_0LB1RG_---1RB") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_144_01 : ~halts (TM_from_str "1RB1LF_1LC0RD_1LA1LB_---1RE_0RB1RC_1LG0LG_0LA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LD_1RA1RB_---1LE_0LB1LC_1RG0RG_0RA0LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_144_02 : ~halts (TM_from_str "1RB1LF_1LC0RE_0RB0LD_1LC0RG_1RA0RA_0LB0LF_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LE_0LB0RD_1RC0LG_1LA0LA_0RB0RF_1LD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_144_03 : ~halts (TM_from_str "1RB1LF_1LC0RE_1LA0LD_1LB1LD_1RB1RF_0RB0LG_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LE_1RA0RD_1RB1RD_1LB1LF_0LB0RG_---1LA") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_144_04 : ~halts (TM_from_str "1RB1LF_1LC0RF_0LE0LD_1LC1LG_1RA0RA_0RC0LG_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LF_0RE0RD_1RC1RG_1LA0LA_0LC0RG_1RA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_144_05 : ~halts (TM_from_str "1RB1LF_1LC0RF_1RD1LB_1LA0RE_---0RA_1RE1LG_0LC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LF_1LD1RB_1RA0LE_---0LA_1LE1RG_0RC1RA") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_144_06 : ~halts (TM_from_str "1RB1LF_1LC0RF_1RD1LB_1RF0RE_---0RA_1RE1LG_0LC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LF_1LD1RB_1LF0LE_---0LA_1LE1RG_0RC1RA") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_144_07 : ~halts (TM_from_str "1RB1LF_1LC0RF_1RE1LD_0LC0LG_0RF0RA_1LC0RD_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LF_1LE1RD_0RC0RG_0LF0LA_1RC0LD_0RE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_144_08 : ~halts (TM_from_str "1RB1LF_1LC0RG_0LD1LC_1LE1LC_1RA0RD_---1LA_1RE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LG_0RD1RC_1RE1RC_1LA0LD_---1RA_1LE1LG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_144_09 : ~halts (TM_from_str "1RB1LF_1LC0RG_1LA1LD_1LE---_1LF0RB_0LC0LD_1RE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LG_1RA1RD_1RE---_1RF0LB_0RC0RD_1LE1RG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_144_10 : ~halts (TM_from_str "1RB1LF_1LC0RG_1LC1LD_0RD0LE_1LF---_1RG0LF_1LC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LG_1RC1RD_0LD0RE_1RF---_1LG0RF_1RC0LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_144_11 : ~halts (TM_from_str "1RB1LF_1LC0RG_1LD1RC_1RA0LE_0LC1LE_---1LA_1RD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LG_1RD1LC_1LA0RE_0RC1RE_---1RA_1LD1LG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_144_12 : ~halts (TM_from_str "1RB1LF_1LC0RG_1LD1RD_0RA1RE_1RF1RC_1LA0LA_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LG_1RD1LD_0LA1LE_1LF1LC_1RA0RA_---0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_144_13 : ~halts (TM_from_str "1RB1LF_1LC0RG_1RA0LD_0LE1LD_1LC1RE_---1LA_1RC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LG_1LA0RD_0RE1RD_1RC1LE_---1RA_1LC1LG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_144_14 : ~halts (TM_from_str "1RB1LF_1LC1LA_1RD0LB_1RA0RE_0RC---_1RG0LF_1RF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1RA_1LD0RB_1LA0LE_0LC---_1LG0RF_1LF0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_144_15 : ~halts (TM_from_str "1RB1LF_1LC1RE_1LA0LD_0LB0LC_0RB1RE_0RG0LF_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LE_1RA0RD_0RB0RC_0LB1LE_0LG0RF_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_144_16 : ~halts (TM_from_str "1RB1LF_1LC1RF_0RB0LD_0RE0RC_1RD0RG_1LA0LA_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LF_0LB0RD_0LE0LC_1LD0LG_1RA0RA_---0LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_144_17 : ~halts (TM_from_str "1RB1LF_1LC1RG_---1LD_0LE1RG_1LF0LB_0RD0LF_0RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LG_---1RD_0RE1LG_1RF0RB_0LD0RF_0LA1LF") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_144_18 : ~halts (TM_from_str "1RB1LF_1LC1RG_1LE1LD_0LC0LA_0RA0LE_0RG---_1RE0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LG_1RE1RD_0RC0RA_0LA0RE_0LG---_1LE0LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_144_19 : ~halts (TM_from_str "1RB1LF_1RC---_0RD0LE_1LD1RC_0LB0LA_0RC0LG_1RF0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC---_0LD0RE_1RD1LC_0RB0RA_0LC0RG_1LF0RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_144_20 : ~halts (TM_from_str "1RB1LF_1RC---_1LD1LE_1RF0LC_0LD1LG_1RA0RG_1RD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC---_1RD1RE_1LF0RC_0RD1RG_1LA0LG_1LD0LC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_144_21 : ~halts (TM_from_str "1RB1LF_1RC---_1RD0LA_1LE0RC_1LA0LF_0LG1LC_1RC1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC---_1LD0RA_1RE0LC_1RA0RF_0RG1RC_1LC1RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_144_22 : ~halts (TM_from_str "1RB1LF_1RC---_1RD1RG_1LE0RC_1LB0LF_0LA0LG_1RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC---_1LD1LG_1RE0LC_1RB0RF_0RA0RG_1LD0RD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_144_23 : ~halts (TM_from_str "1RB1LF_1RC0LA_0RD---_1LD1RE_0RD0LB_1RG0LF_0RC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0RA_0LD---_1RD1LE_0LD0RB_1LG0RF_0LC0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_144_24 : ~halts (TM_from_str "1RB1LF_1RC0LA_1RD0LB_1RE1RG_1LB0RC_0LE0RF_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0RA_1LD0RB_1LE1LG_1RB0LC_0RE0LF_0LE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
