(* CTL7D_2694.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2694) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2694_00 : ~halts (TM_from_str "1RB1RC_1RC1RG_1LD0RF_1RA0LE_0RC0LD_1RA1RA_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC1LG_1RD0LF_1LA0RE_0LC0RD_1LA1LA_1RF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2694_01 : ~halts (TM_from_str "1RB1RD_0LB0RC_1LD1RA_1LE1RB_1LF0LD_1LG0RC_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0RB0LC_1RD1LA_1RE1LB_1RF0RD_1RG0LC_0LB---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2694_02 : ~halts (TM_from_str "1RB1RD_0LC1RC_1LD0LB_1RE0LG_0RA1RF_1RD---_0LE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0RC1LC_1RD0RB_1LE0RG_0LA1LF_1LD---_0RE0RC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2694_03 : ~halts (TM_from_str "1RB1RD_0RC0LC_1LD0LF_1LE0RB_1RA1LB_1RB1LG_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC0RC_1RD0RF_1RE0LB_1LA1RB_1LB1RG_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2694_04 : ~halts (TM_from_str "1RB1RD_0RC1RA_0LD0RF_1LE---_1RF0LE_1LG0LF_1RB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC1LA_0RD0LF_1RE---_1LF0RE_1RG0RF_1LB0RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2694_05 : ~halts (TM_from_str "1RB1RD_0RC1RC_0LD0RA_1LE1LG_1LB0LF_1LA0LC_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC1LC_0RD0LA_1RE1RG_1RB0RF_1RA0RC_---0RA") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2694_06 : ~halts (TM_from_str "1RB1RD_0RC1RG_0RD---_1LD0LE_1RF0LF_1RB0LA_1RF1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC1LG_0LD---_1RD0RE_1LF0RF_1LB0RA_1LF1RA") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2694_07 : ~halts (TM_from_str "1RB1RD_0RC1RG_1LD0LF_0LE0RB_1RF1LC_1RA0LA_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC1LG_1RD0RF_0RE0LB_1LF1RC_1LA0RA_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2694_08 : ~halts (TM_from_str "1RB1RD_1LC0LA_---0RA_0RE1RA_1LF1RE_1LG0LB_1LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RA_---0LA_0LE1LA_1RF1LE_1RG0RB_1RA0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2694_09 : ~halts (TM_from_str "1RB1RD_1LC0LG_1LF1LD_0RE0RA_1LB0LC_0RA0LB_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RG_1RF1RD_0LE0LA_1RB0RC_0LA0RB_---1LA") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2694_10 : ~halts (TM_from_str "1RB1RD_1LC0RE_0RA1LD_0LC0LE_1RF1LE_1RG1RC_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LE_0LA1RD_0RC0RE_1LF1RE_1LG1LC_---0LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2694_11 : ~halts (TM_from_str "1RB1RD_1LC0RF_1LD0LB_1RE0RG_---0RA_1LC1LG_1LB1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LF_1RD0RB_1LE0LG_---0LA_1RC1RG_1RB1RD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2694_12 : ~halts (TM_from_str "1RB1RD_1LC1LA_1RA0LB_1LD0RE_1RF1RA_---1LG_1LB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RA_1LA0RB_1RD0LE_1LF1LA_---1RG_1RB0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2694_13 : ~halts (TM_from_str "1RB1RD_1LC1LB_1RD0LB_0RA1RE_0RF1RF_0RG1RD_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RB_1LD0RB_0LA1LE_0LF1LF_0LG1LD_---1LB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2694_14 : ~halts (TM_from_str "1RB1RD_1LC1LG_0RA0LB_1LE0RE_---1RF_1RC1RF_0LC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RG_0LA0RB_1RE0LE_---1LF_1LC1LF_0RC1RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2694_15 : ~halts (TM_from_str "1RB1RD_1LC1RA_1RD0LC_1RE---_1RF0LA_1LG0RG_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LA_1LD0RC_1LE---_1LF0RA_1RG0LG_1LA0RG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2694_16 : ~halts (TM_from_str "1RB1RD_1LC1RB_0LF0LD_1LE0RF_0RA1LB_0LG0LB_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LB_0RF0RD_1RE0LF_0LA1RB_0RG0RB_0LE---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2694_17 : ~halts (TM_from_str "1RB1RD_1LC1RF_1RB0LD_1LE0LG_1LA1LF_0RA0LE_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LF_1LB0RD_1RE0RG_1RA1RF_0LA0RE_---1RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2694_18 : ~halts (TM_from_str "1RB1RD_1RC---_0LD0LF_0RG1RE_1LF0RA_0LC1LC_1RD1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC---_0RD0RF_0LG1LE_1RF0LA_0RC1RC_1LD1RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2694_19 : ~halts (TM_from_str "1RB1RD_1RC---_1RD0LF_1LE0RG_---1LC_0LA0LC_1RA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC---_1LD0RF_1RE0LG_---1RC_0RA0RC_1LA1RC") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2694_20 : ~halts (TM_from_str "1RB1RD_1RC---_1RD0LF_1LE0RG_1RD1LC_0LA0LC_1RA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC---_1LD0RF_1RE0LG_1LD1RC_0RA0RC_1LA1RE") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2694_21 : ~halts (TM_from_str "1RB1RD_1RC0LD_1LB0RA_1LF0LE_0LB---_1LG0RF_1RC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RD_1RB0LA_1RF0RE_0RB---_1RG0LF_1LC0LD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2694_22 : ~halts (TM_from_str "1RB1RD_1RC0LD_1LB0RF_1RE0LB_0RC---_1LC1RG_1RB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RD_1RB0LF_1LE0RB_0LC---_1RC1LG_1LB0LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2694_23 : ~halts (TM_from_str "1RB1RD_1RC0LF_1LD1LC_1RG1RE_---0LF_0LB1LB_0RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RF_1RD1RC_1LG1LE_---0RF_0RB1RB_0LA0RA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2694_24 : ~halts (TM_from_str "1RB1RD_1RC0RG_1LD0RA_1RF1LE_0LA0RD_1RB0LF_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0LG_1RD0LA_1LF1RE_0RA0LD_1LB0RF_1LB---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
