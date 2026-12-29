(* CTL7D_6822.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6822) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6822_00 : ~halts (TM_from_str "1RB1RD_1LC0RF_1LA1RA_1RE0LD_0LB1RF_0RE1RG_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LF_1RA1LA_1LE0RD_0RB1LF_0LE1LG_0LB---") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6822_01 : ~halts (TM_from_str "1RB1RD_1LC0RF_1LB1LD_1RE1RB_1RB0LA_---0RG_0RC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LF_1RB1RD_1LE1LB_1LB0RA_---0LG_0LC0RC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6822_02 : ~halts (TM_from_str "1RB1RD_1LC1LB_1LD0LB_0RA1RE_0RB1RF_0RG1RD_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RB_1RD0RB_0LA1LE_0LB1LF_0LG1LD_---1LD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6822_03 : ~halts (TM_from_str "1RB1RD_1LC1LB_1LD0LB_0RA1RE_1LC1RF_0RG1RD_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RB_1RD0RB_0LA1LE_1RC1LF_0LG1LD_---1LD") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6822_04 : ~halts (TM_from_str "1RB1RD_1LC1LE_0LE0LD_1LB1RG_1RA0RF_---1LD_0RE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RE_0RE0RD_1RB1LG_1LA0LF_---1RD_0LE0LA") (RWL_mod_FAR 20000 10000 2 3200 2 3 3 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6822_05 : ~halts (TM_from_str "1RB1RD_1LC1RC_1RF0LD_0LE0LC_0RC0LB_1RG---_0RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LC_1LF0RD_0RE0RC_0LC0RB_1LG---_0LA0LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6822_06 : ~halts (TM_from_str "1RB1RD_1RC0LA_1LC1LA_0LG0RE_---0RF_0RC0LC_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RA_1RC1RA_0RG0LE_---0LF_0LC0RC_---1LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6822_07 : ~halts (TM_from_str "1RB1RD_1RC0LG_1LC1LA_---0RE_---0RF_0RC0LC_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RG_1RC1RA_---0LE_---0LF_0LC0RC_---1LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6822_08 : ~halts (TM_from_str "1RB1RD_1RC0LG_1LC1LA_0LG0RE_---0RF_0RC0LD_0RC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RG_1RC1RA_0RG0LE_---0LF_0LC0RD_0LC1LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6822_09 : ~halts (TM_from_str "1RB1RD_1RC0LG_1LC1LA_0RC0RE_---0RF_0LG0LC_0RD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RG_1RC1RA_0LC0LE_---0LF_0RG0RC_0LD1LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6822_10 : ~halts (TM_from_str "1RB1RD_1RC0LG_1LC1LA_0RE0LA_---0RF_0RC0LG_1LC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RG_1RC1RA_0LE0RA_---0LF_0LC0RG_1RC1LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6822_11 : ~halts (TM_from_str "1RB1RD_1RC0RD_1LD---_1LG1LE_1RG0RF_1RG0LC_1RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0LD_1RD---_1RG1RE_1LG0LF_1LG0RC_1LA1LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6822_12 : ~halts (TM_from_str "1RB1RD_1RC0RG_1LA1RG_1LE0RD_1LF---_0RC0LF_0LA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0LG_1RA1LG_1RE0LD_1RF---_0LC0RF_0RA1LF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6822_13 : ~halts (TM_from_str "1RB1RD_1RC0RG_1LC1LA_---0RE_---0RF_0RC0LC_0LA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0LG_1RC1RA_---0LE_---0LF_0LC0RC_0RA1RA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6822_14 : ~halts (TM_from_str "1RB1RD_1RC0RG_1LC1LA_0RC0RE_---0RF_0RC0LC_0LA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0LG_1RC1RA_0LC0LE_---0LF_0LC0RC_0RA1RD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6822_15 : ~halts (TM_from_str "1RB1RD_1RC0RG_1LC1LA_1LG0RE_---0RF_0RC0LD_0LA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0LG_1RC1RA_1RG0LE_---0LF_0LC0RD_0RA1RA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6822_16 : ~halts (TM_from_str "1RB1RD_1RC0RG_1LC1LA_1RB0RE_---0RF_0RC0LC_0LD1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0LG_1RC1RA_1LB0LE_---0LF_0LC0RC_0RD1RF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6822_17 : ~halts (TM_from_str "1RB1RD_1RC1LB_1LD0RE_1RE1RA_1LF1RE_0LG0LB_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1RB_1RD0LE_1LE1LA_1RF1LE_0RG0RB_---0RE") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6822_18 : ~halts (TM_from_str "1RB1RD_1RC1LB_1RD0RE_1LE1RA_1LF1RE_0LG0LB_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1RB_1LD0LE_1RE1LA_1RF1LE_0RG0RB_---1RF") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6822_19 : ~halts (TM_from_str "1RB1RD_1RC1LB_1RD0RE_1RE1RA_1LF1RE_0LG0LB_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1RB_1LD0LE_1LE1LA_1RF1LE_0RG0RB_---0RE") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6822_20 : ~halts (TM_from_str "1RB1RD_1RC1RB_1LC1LA_0LF0RE_0LD0RF_0RC0LG_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1LB_1RC1RA_0RF0LE_0RD0LF_0LC0RG_1LE---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6822_21 : ~halts (TM_from_str "1RB1RD_1RC1RB_1LC1LA_0RF0RE_---1LD_0LG0RG_0RC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1LB_1RC1RA_0LF0LE_---1RD_0RG0LG_0LC0RF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6822_22 : ~halts (TM_from_str "1RB1RD_1RC1RB_1LC1LA_1LG0RE_---0RF_0RC0LG_0LD1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1LB_1RC1RA_1RG0LE_---0LF_0LC0RG_0RD1LF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6822_23 : ~halts (TM_from_str "1RB1RE_0LC1RC_1RD1RC_1LD1LA_0LG0RF_---0RG_0RD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC1LC_1LD1LC_1RD1RA_0RG0LF_---0LG_0LD0RE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6822_24 : ~halts (TM_from_str "1RB1RE_0RC0RB_1LD0RD_0LE0RF_1LE0LF_1LG1LA_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0LB_1RD0LD_0RE0LF_1RE0RF_1RG1RA_1LD---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
