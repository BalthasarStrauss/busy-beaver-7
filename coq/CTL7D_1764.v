(* CTL7D_1764.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1764) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1764_00 : ~halts (TM_from_str "1RB1LA_1LC0RA_1LD1LC_1RB1RE_---1LF_0LG0RE_1LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_1RD1RC_1LB1LE_---1RF_0RG0LE_1RA0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1764_01 : ~halts (TM_from_str "1RB1LA_1LC0RA_1RF1LD_1RC1LE_1LC0LG_---0LA_0RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_1LF1RD_1LC1RE_1RC0RG_---0RA_0LB0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1764_02 : ~halts (TM_from_str "1RB1LA_1LC0RD_0LD0LC_0RE0LA_1RF---_1RF0RG_1RA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LD_0RD0RC_0LE0RA_1LF---_1LF0LG_1LA1RA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1764_03 : ~halts (TM_from_str "1RB1LA_1LC0RD_1LE1RA_---1RE_1RF1LF_1RB0RG_0RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LD_1RE1LA_---1LE_1LF1RF_1LB0LG_0LA0RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1764_04 : ~halts (TM_from_str "1RB1LA_1LC0RD_1RD1LC_0RE0LA_1RF0LC_1LA1RG_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LD_1LD1RC_0LE0RA_1LF0RC_1RA1LG_---1LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1764_05 : ~halts (TM_from_str "1RB1LA_1LC0RE_1LD0LB_0RA1LG_0LF0RA_1RB1LC_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LE_1RD0RB_0LA1RG_0RF0LA_1LB1RC_1RF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1764_06 : ~halts (TM_from_str "1RB1LA_1LC1LF_1LA0LD_1RE0LE_0RF0LG_1LC1RE_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC1RF_1RA0RD_1LE0RE_0LF0RG_1RC1LE_---1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1764_07 : ~halts (TM_from_str "1RB1LA_1LC1LG_1LA0LD_1RE0LE_0RF1LG_1LC1RE_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC1RG_1RA0RD_1LE0RE_0LF1RG_1RC1LE_---0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1764_08 : ~halts (TM_from_str "1RB1LA_1LC1RB_1LE1RD_0LA0RB_1RB1LF_0LC0LG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC1LB_1RE1LD_0RA0LB_1LB1RF_0RC0RG_---0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1764_09 : ~halts (TM_from_str "1RB1LA_1LC1RE_0LA1RD_---0RB_1RF0LG_0RC0RB_0RF0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC1LE_0RA1LD_---0LB_1LF0RG_0LC0LB_0LF0RE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1764_10 : ~halts (TM_from_str "1RB1LA_1RC0LD_0LA0RF_---0LE_1LC0LB_1LG1RF_0LG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0RD_0RA0LF_---0RE_1RC0RB_1RG1LF_0RG0LC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1764_11 : ~halts (TM_from_str "1RB1LA_1RC0LD_0LB0RE_---1RE_1LF0RG_0LG0LA_1RD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0RD_0RB0LE_---1LE_1RF0LG_0RG0RA_1LD1RG") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1764_12 : ~halts (TM_from_str "1RB1LA_1RC0RA_0LD1LC_---0RE_1LF0LD_0LG0LC_1LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LA_0RD1RC_---0LE_1RF0RD_0RG0RC_1RA0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1764_13 : ~halts (TM_from_str "1RB1LA_1RC0RF_1LD1RB_1LE0LD_0LF1LG_1RA0LA_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LF_1RD1LB_1RE0RD_0RF1RG_1LA0RA_---0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1764_14 : ~halts (TM_from_str "1RB1LA_1RC1LD_1LA0LF_0RG1LE_1RF0LC_---0RD_0LA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1RD_1RA0RF_0LG1RE_1LF0RC_---0LD_0RA0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1764_15 : ~halts (TM_from_str "1RB1LA_1RC1LE_0RD1RF_1LE0LB_0LA1LD_1RB0RG_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1RE_0LD1LF_1RE0RB_0RA1RD_1LB0LG_---0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1764_16 : ~halts (TM_from_str "1RB1LA_1RC1LE_1RD0RE_1LA0LB_1RF0LE_0RG---_0RD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1RE_1LD0LE_1RA0RB_1LF0RE_0LG---_0LD0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1764_17 : ~halts (TM_from_str "1RB1LA_1RC1LF_0RD1RE_0LE1LD_1LF0RG_---0LA_0RF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1RF_0LD1LE_0RE1RD_1RF0LG_---0RA_0LF1RG") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1764_18 : ~halts (TM_from_str "1RB1LA_1RC1RB_1LD0RC_0LE1LC_1LA1LF_0LC0LG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1LB_1RD0LC_0RE1RC_1RA1RF_0RC0RG_---0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1764_19 : ~halts (TM_from_str "1RB1LA_1RC1RD_0RD0LG_1LE0RA_1LF0LF_1LC0LB_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1LD_0LD0RG_1RE0LA_1RF0RF_1RC0RB_---1LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1764_20 : ~halts (TM_from_str "1RB1LB_0LC0LA_0RD1LD_1RE1LA_---1LF_1RG1RF_0LD0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RC0RA_0LD1RD_1LE1RA_---1RF_1LG1LF_0RD0LD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1764_21 : ~halts (TM_from_str "1RB1LB_0LC1RC_1RE1LD_1LE0RA_0RF1LC_---1RG_0RG1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RC1LC_1LE1RD_1RE0LA_0LF1RC_---1LG_0LG1LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1764_22 : ~halts (TM_from_str "1RB1LB_0LC1RD_---1LA_1RE0LD_0RF1RG_1LD0RA_0LC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RC1LD_---1RA_1LE0RD_0LF1LG_1RD0LA_0RC0LD") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1764_23 : ~halts (TM_from_str "1RB1LB_0LC1RG_1LD1LC_1RE1RA_0RF1RE_1RA0RC_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RC1LG_1RD1RC_1LE1LA_0LF1LE_1LA0LC_---0RA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1764_24 : ~halts (TM_from_str "1RB1LB_0RC0RF_1LD1LF_1RE1LG_1LA0LB_1RD0LD_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0LF_1RD1RF_1LE1RG_1RA0RB_1LD0RD_---0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
