(* CTL7D_2036.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2036) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2036_00 : ~halts (TM_from_str "1RB1RG_1LC0RD_0RF0LD_1RE0LE_1LB1LB_1RB1RA_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LD_0LF0RD_1LE0RE_1RB1RB_1LB1LA_0LC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2036_01 : ~halts (TM_from_str "1RB1RG_1LC0RD_0RF0LD_1RE1LG_0LE1LB_1RB1RA_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LD_0LF0RD_1LE1RG_0RE1RB_1LB1LA_0LC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2036_02 : ~halts (TM_from_str "1RB1RG_1LC0RD_1LA0LC_0RE0LF_1LF1RA_0LB1RE_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LD_1RA0RC_0LE0RF_1RF1LA_0RB1LE_1LD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2036_03 : ~halts (TM_from_str "1RB1RG_1LC0RD_1LA0LC_0RE1LE_0LF1RA_0RB1LC_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LD_1RA0RC_0LE1RE_0RF1LA_0LB1RC_1LE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2036_04 : ~halts (TM_from_str "1RB1RG_1LC0RD_1LD0LB_1RE1LC_1RF1RC_0LF1RA_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LD_1RD0RB_1LE1RC_1LF1LC_0RF1LA_---1LE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2036_05 : ~halts (TM_from_str "1RB1RG_1LC0RD_1LD0LC_1RE0LF_0RA0RD_0LC0LF_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LD_1RD0RC_1LE0RF_0LA0LD_0RC0RF_0LC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2036_06 : ~halts (TM_from_str "1RB1RG_1LC0RD_1LD0LC_1RE0LF_0RA0RD_0LC0RB_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LD_1RD0RC_1LE0RF_0LA0LD_0RC0LB_0LC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2036_07 : ~halts (TM_from_str "1RB1RG_1LC0RD_1LD0LC_1RE0RF_0RA0RD_1RD0LB_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LD_1RD0RC_1LE0LF_0LA0LD_1LD0RB_0LF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2036_08 : ~halts (TM_from_str "1RB1RG_1LC0RD_1LD0LC_1RE1LF_0RA0RD_1RC0LG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LD_1RD0RC_1LE1RF_0LA0LD_1LC0RG_0LC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2036_09 : ~halts (TM_from_str "1RB1RG_1LC0RD_1LD0LC_1RE1LF_0RA0RD_1RC1LA_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LD_1RD0RC_1LE1RF_0LA0LD_1LC1RA_0LC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2036_10 : ~halts (TM_from_str "1RB1RG_1LC0RD_1LD0LC_1RE1LF_0RA0RD_1RC1LD_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LD_1RD0RC_1LE1RF_0LA0LD_1LC1RD_0LC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2036_11 : ~halts (TM_from_str "1RB1RG_1LC0RD_1LD0LC_1RE1LF_1RC0RA_1LA0LF_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LD_1RD0RC_1LE1RF_1LC0LA_1RA0RF_---1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2036_12 : ~halts (TM_from_str "1RB1RG_1LC0RD_1LE0LD_1RE0LA_1RF0LC_1RA0RE_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LD_1RE0RD_1LE0RA_1LF0RC_1LA0LE_1RF---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2036_13 : ~halts (TM_from_str "1RB1RG_1LC0RD_1LE1LD_0RE0RC_1RF0LC_1RA1RE_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LD_1RE1RD_0LE0LC_1LF0RC_1LA1LE_1LB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2036_14 : ~halts (TM_from_str "1RB1RG_1LC0RD_1RE0LD_0LC0LF_1RA0RC_1LD1LD_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LD_1LE0RD_0RC0RF_1LA0LC_1RD1RD_0LC---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2036_15 : ~halts (TM_from_str "1RB1RG_1LC0RD_1RE1LA_1LB0RC_1RF0LE_0LC1RA_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LD_1LE1RA_1RB0LC_1LF0RE_0RC1LA_---0RB") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2036_16 : ~halts (TM_from_str "1RB1RG_1LC0RD_1RE1LD_0LC1RF_0LD---_0RA0LG_0RD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LD_1LE1RD_0RC1LF_0RD---_0LA0RG_0LD0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2036_17 : ~halts (TM_from_str "1RB1RG_1LC0RD_1RE1LD_0LE1RE_0RA0LF_1RA0LC_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LD_1LE1RD_0RE1LE_0LA0RF_1LA0RC_---1LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2036_18 : ~halts (TM_from_str "1RB1RG_1LC0RD_1RF0LD_0RE0LC_0LB1RF_1RA0RC_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LD_1LF0RD_0LE0RC_0RB1LF_1LA0LC_1LB---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2036_19 : ~halts (TM_from_str "1RB1RG_1LC0RD_1RF0LD_1LE1LA_0LF0LB_0RA0RC_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LD_1LF0RD_1RE1RA_0RF0RB_0LA0LC_1RB---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2036_20 : ~halts (TM_from_str "1RB1RG_1LC0RD_1RF0LD_1RA1LE_1RC0LE_1LB0RA_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LD_1LF0RD_1LA1RE_1LC0RE_1RB0LA_1LF---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2036_21 : ~halts (TM_from_str "1RB1RG_1LC0RE_---0LD_1LA1LG_1RF0LG_1RB0RE_1LE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LE_---0RD_1RA1RG_1LF0RG_1LB0LE_1RE0RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2036_22 : ~halts (TM_from_str "1RB1RG_1LC0RE_---1LD_1LA0LA_1RA0RF_0RG0LE_0LC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LE_---1RD_1RA0RA_1LA0LF_0LG0RE_0RC0RA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2036_23 : ~halts (TM_from_str "1RB1RG_1LC0RE_---1LD_1LE1LB_1LF0LD_0RA0LE_1RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LE_---1RD_1RE1RB_1RF0RD_0LA0RE_1LA0LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2036_24 : ~halts (TM_from_str "1RB1RG_1LC0RE_0LD0LB_0RA0LF_1RD0RC_1LE1LA_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LE_0RD0RB_0LA0RF_1LD0LC_1RE1RA_0LD---") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
