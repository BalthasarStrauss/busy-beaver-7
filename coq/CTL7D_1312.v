(* CTL7D_1312.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1312) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1312_00 : ~halts (TM_from_str "1RB1RA_0RC0RF_1LC1RD_1LA0LE_0RG0LD_1RB---_0RG1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0LF_1RC1LD_1RA0RE_0LG0RD_1LB---_0LG1RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1312_01 : ~halts (TM_from_str "1RB1RA_0RC0RF_1RD0LG_1RE1LA_0LB---_1LG0RF_1LC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0LF_1LD0RG_1LE1RA_0RB---_1RG0LF_1RC0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1312_02 : ~halts (TM_from_str "1RB1RA_0RC0RF_1RD0LG_1RE1LA_0LF---_1LG0RF_1LC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0LF_1LD0RG_1LE1RA_0RF---_1RG0LF_1RC0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1312_03 : ~halts (TM_from_str "1RB1RA_0RC0RF_1RD1LF_1LE1LD_0RA0LD_0RG1RE_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0LF_1LD1RF_1RE1RD_0LA0RD_0LG1LE_---0RA") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1312_04 : ~halts (TM_from_str "1RB1RA_0RC0RG_0LD0LF_1LE1LD_1RA1LF_1RC0LC_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0LG_0RD0RF_1RE1RD_1LA1RF_1LC0RC_1LE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1312_05 : ~halts (TM_from_str "1RB1RA_0RC0RG_0RD1RB_1LE1RA_1LF0LF_0LB0LE_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0LG_0LD1LB_1RE1LA_1RF0RF_0RB0RE_1LE---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1312_06 : ~halts (TM_from_str "1RB1RA_0RC0RG_1LD1LG_0RE1LC_---1RF_1RC0RA_0RD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0LG_1RD1RG_0LE1RC_---1LF_1LC0LA_0LD0RC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1312_07 : ~halts (TM_from_str "1RB1RA_0RC0RG_1LD1RE_1LE0LC_1LF0LD_0RA1LD_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0LG_1RD1LE_1RE0RC_1RF0RD_0LA1RD_---1RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1312_08 : ~halts (TM_from_str "1RB1RA_0RC0RG_1RD0LF_0RE1RA_1LF---_1LC0LC_1LF0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0LG_1LD0RF_0LE1LA_1RF---_1RC0RC_1RF0LG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1312_09 : ~halts (TM_from_str "1RB1RA_0RC0RG_1RD1LA_1LE1RC_1LF0LE_1RC0LF_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0LG_1LD1RA_1RE1LC_1RF0RE_1LC0RF_0LC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1312_10 : ~halts (TM_from_str "1RB1RA_0RC1LA_1RD0LE_1RE0LB_1LF0LG_1LC0LF_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC1RA_1LD0RE_1LE0RB_1RF0RG_1RC0RF_---1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1312_11 : ~halts (TM_from_str "1RB1RA_0RC1LA_1RD0LE_1RE0LB_1LF1LG_1LC0LF_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC1RA_1LD0RE_1LE0RB_1RF1RG_1RC0RF_---0LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1312_12 : ~halts (TM_from_str "1RB1RA_0RC1LB_1LD0RF_1LE0LD_0RA0LC_1LC1RG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC1RB_1RD0LF_1RE0RD_0LA0RC_1RC1LG_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1312_13 : ~halts (TM_from_str "1RB1RA_0RC1LB_1RD0LF_1RE0RD_1LC1RG_1LC0LF_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC1RB_1LD0RF_1LE0LD_1RC1LG_1RC0RF_1RA---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1312_14 : ~halts (TM_from_str "1RB1RA_0RC1LB_1RD0LF_1RE0RD_1LF1RG_1LC0LF_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC1RB_1LD0RF_1LE0LD_1RF1LG_1RC0RF_1RA---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1312_15 : ~halts (TM_from_str "1RB1RA_0RC1LB_1RD1LF_0RE1RA_0LF1RF_1LC1RG_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC1RB_1LD1RF_0LE1LA_0RF1LF_1RC1LG_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1312_16 : ~halts (TM_from_str "1RB1RA_0RC1LD_0RD1RF_1LE0LD_1LB0RB_---1RG_1RD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC1RD_0LD1LF_1RE0RD_1RB0LB_---1LG_1LD0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1312_17 : ~halts (TM_from_str "1RB1RA_0RC1LD_1LA1RD_0RA1LE_---1LF_1RC0LG_1LB1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC1RD_1RA1LD_0LA1RE_---1RF_1LC0RG_1RB1RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1312_18 : ~halts (TM_from_str "1RB1RA_0RC1LD_1LC1RD_0RA1LE_---1LF_1RC0LG_1LB1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC1RD_1RC1LD_0LA1RE_---1RF_1LC0RG_1RB1RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1312_19 : ~halts (TM_from_str "1RB1RA_0RC1LD_1LD1RA_0RE0LG_1LF1RD_1LB0LE_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC1RD_1RD1LA_0LE0RG_1RF1LD_1RB0RE_---0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1312_20 : ~halts (TM_from_str "1RB1RA_0RC1LD_1RD1RA_0RE0LG_1LF1RD_1LB0LE_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC1RD_1LD1LA_0LE0RG_1RF1LD_1RB0RE_---0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1312_21 : ~halts (TM_from_str "1RB1RA_0RC1LE_1RD1RA_1LB0LF_0RF0LG_1LD1RE_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC1RE_1LD1LA_1RB0RF_0LF0RG_1RD1LE_---0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1312_22 : ~halts (TM_from_str "1RB1RA_0RC1LE_1RD1RF_1RE0LF_1LB0LE_1RG0RA_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC1RE_1LD1LF_1LE0RF_1RB0RE_1LG0LA_---1RA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1312_23 : ~halts (TM_from_str "1RB1RA_0RC1LF_0LD1LE_1LE0LG_1LF1LC_0RA0RG_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC1RF_0RD1RE_1RE0RG_1RF1RC_0LA0LG_---0LE") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1312_24 : ~halts (TM_from_str "1RB1RA_0RC1LF_0LD1RA_1LE1RF_1LB0LD_0RD0LG_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC1RF_0RD1LA_1RE1LF_1RB0RD_0LD0RG_---0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
