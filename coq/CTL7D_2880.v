(* CTL7D_2880.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2880) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2880_00 : ~halts (TM_from_str "1RB1RF_1LC1RE_1RF0RD_1LA1LD_1LF0RC_1RD1LG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LE_1LF0LD_1RA1RD_1RF0LC_1LD1RG_---0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2880_01 : ~halts (TM_from_str "1RB1RF_1LC1RG_---0LD_0LE1LG_0LF0LF_1RA0RA_1RF1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LG_---0RD_0RE1RG_0RF0RF_1LA0LA_1LF1LC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2880_02 : ~halts (TM_from_str "1RB1RF_1RC0LE_1LD0RF_---0LB_1LF1LB_1RA0LG_1LE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RE_1RD0LF_---0RB_1RF1RB_1LA0RG_1RE0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2880_03 : ~halts (TM_from_str "1RB1RF_1RC0LG_1LD1RE_1LE1LD_1RA0LD_0RB0RE_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RG_1RD1LE_1RE1RD_1LA0RD_0LB0LE_1LF---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2880_04 : ~halts (TM_from_str "1RB1RF_1RC0RG_1LD1LB_1RA0LE_1LG1LD_1LB---_0LD0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0LG_1RD1RB_1LA0RE_1RG1RD_1RB---_0RD0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2880_05 : ~halts (TM_from_str "1RB1RF_1RC1RE_1LD1LA_1RC0LE_0RA0LD_1RG0RC_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1LE_1RD1RA_1LC0RE_0LA0RD_1LG0LC_0LB---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2880_06 : ~halts (TM_from_str "1RB1RF_1RC1RG_1LD1LE_1RA0RC_0LC0RF_0RB0LE_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1LG_1RD1RE_1LA0LC_0RC0LF_0LB0RE_0LD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2880_07 : ~halts (TM_from_str "1RB1RG_0LC---_---1LD_1LE0LD_1LF1LE_1RA1LF_1RF0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC---_---1RD_1RE0RD_1RF1RE_1LA1RF_1LF0LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2880_08 : ~halts (TM_from_str "1RB1RG_0LC---_0LD1LC_1RE0LE_0RF1LA_1LG0RC_1RC1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC---_0RD1RC_1LE0RE_0LF1RA_1RG0LC_1LC1RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2880_09 : ~halts (TM_from_str "1RB1RG_0LC0RF_1LE0RD_0RB0LD_1LD1RE_0LA1RA_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC0LF_1RE0LD_0LB0RD_1RD1LE_0RA1LA_1RE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2880_10 : ~halts (TM_from_str "1RB1RG_0LC1RF_1RC1LD_1LE0LC_1RF0LD_1RA0LA_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC1LF_1LC1RD_1RE0RC_1LF0RD_1LA0RA_0LE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2880_11 : ~halts (TM_from_str "1RB1RG_0RC---_1LD0RG_1LE0LE_1RB0LF_1RC1LG_1RE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC---_1RD0LG_1RE0RE_1LB0RF_1LC1RG_1LE0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2880_12 : ~halts (TM_from_str "1RB1RG_0RC0LC_1RD1LF_0RE0RG_1RF---_1LC1LA_0LB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0RC_1LD1RF_0LE0LG_1LF---_1RC1RA_0RB0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2880_13 : ~halts (TM_from_str "1RB1RG_0RC0LF_1RD1LD_1RE0RA_1LF0RD_1LB0LE_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0RF_1LD1RD_1LE0LA_1RF0LD_1RB0RE_1RB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2880_14 : ~halts (TM_from_str "1RB1RG_0RC0RF_1LD---_1LD1LE_1LA0LD_0RA1LF_1RD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0LF_1RD---_1RD1RE_1RA0RD_0LA1RF_1LD0LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2880_15 : ~halts (TM_from_str "1RB1RG_0RC1LB_1RD0LD_1LE---_1RA0LF_1RA1RG_0RF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC1RB_1LD0RD_1RE---_1LA0RF_1LA1LG_0LF0RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2880_16 : ~halts (TM_from_str "1RB1RG_0RC1LD_1LD1LF_0LE---_0RF1LC_1RA0LA_1LE0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC1RD_1RD1RF_0RE---_0LF1RC_1LA0RA_1RE0LB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2880_17 : ~halts (TM_from_str "1RB1RG_0RC1LE_1RD1RB_1LC0RF_1RB0LF_1RA0LE_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC1RE_1LD1LB_1RC0LF_1LB0RF_1LA0RE_0RF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2880_18 : ~halts (TM_from_str "1RB1RG_1LC0LA_0RE0LD_0LB0LD_---0RF_1RF1LB_0RA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RA_0LE0RD_0RB0RD_---0LF_1LF1RB_0LA0LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2880_19 : ~halts (TM_from_str "1RB1RG_1LC0LB_1RE0RD_---1RC_1LF1RA_1LB0RG_0RB1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RB_1LE0LD_---1LC_1RF1LA_1RB0LG_0LB1RE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2880_20 : ~halts (TM_from_str "1RB1RG_1LC0LE_1RD0LD_1RE0LF_1LD---_1RG0LD_0RA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RE_1LD0RD_1LE0RF_1RD---_1LG0RD_0LA0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2880_21 : ~halts (TM_from_str "1RB1RG_1LC0RA_0LF1LD_1LE0LE_1RC0LD_---1LA_0RF1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LA_0RF1RD_1RE0RE_1LC0RD_---1RA_0LF1LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2880_22 : ~halts (TM_from_str "1RB1RG_1LC0RA_1LD0LC_1RE0LE_0LC1LF_0LA0RA_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LA_1RD0RC_1LE0RE_0RC1RF_0RA0LA_1LF---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2880_23 : ~halts (TM_from_str "1RB1RG_1LC0RB_0RD0LD_1LE1LE_1RF0LC_1RA1RE_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LB_0LD0RD_1RE1RE_1LF0RC_1LA1LE_1LB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2880_24 : ~halts (TM_from_str "1RB1RG_1LC0RC_0RD0LD_1RA0LE_0RF0LA_1RB---_0LE1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LC_0LD0RD_1LA0RE_0LF0RA_1LB---_0RE1LE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
