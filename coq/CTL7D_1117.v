(* CTL7D_1117.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1117) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1117_00 : ~halts (TM_from_str "1RB1LE_1LC0LG_0LA1RD_0RA1RC_1LF0LB_1LB1LF_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0RG_0RA1LD_0LA1LC_1RF0RB_1RB1RF_---0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1117_01 : ~halts (TM_from_str "1RB1LE_1LC0LG_0LA1RD_0RA1RC_1RF0LB_1LB1LF_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0RG_0RA1LD_0LA1LC_1LF0RB_1RB1RF_---0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1117_02 : ~halts (TM_from_str "1RB1LE_1LC0LG_0RA1LD_0LB1LC_1RF0RC_0LF1RE_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0RG_0LA1RD_0RB1RC_1LF0LC_0RF1LE_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1117_03 : ~halts (TM_from_str "1RB1LE_1LC0LG_1RA0LD_1LB0RD_0RD0LF_1RA0LA_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0RG_1LA0RD_1RB0LD_0LD0RF_1LA0RA_---0LC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1117_04 : ~halts (TM_from_str "1RB1LE_1LC0LG_1RA0LD_1LB0RD_1LB0LF_1RA0LA_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0RG_1LA0RD_1RB0LD_1RB0RF_1LA0RA_---0LF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1117_05 : ~halts (TM_from_str "1RB1LE_1LC0LG_1RA0LD_1LB0RE_1LB0LF_1RA0LA_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0RG_1LA0RD_1RB0LE_1RB0RF_1LA0RA_---0LF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1117_06 : ~halts (TM_from_str "1RB1LE_1LC0LG_1RA1LD_1LB0RG_---0LF_1RA0LA_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0RG_1LA1RD_1RB0LG_---0RF_1LA0RA_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1117_07 : ~halts (TM_from_str "1RB1LE_1LC0LG_1RA1LD_1LB1LC_---0LF_1RA0LA_1RA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0RG_1LA1RD_1RB1RC_---0RF_1LA0RA_1LA0LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1117_08 : ~halts (TM_from_str "1RB1LE_1LC0LG_1RA1LD_1LB1LG_---0LF_1RA0LA_0RB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0RG_1LA1RD_1RB1RG_---0RF_1LA0RA_0LB0LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1117_09 : ~halts (TM_from_str "1RB1LE_1LC0RA_---0RD_1LF1RE_1RF1RC_1LG1LE_1RB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LA_---0LD_1RF1LE_1LF1LC_1RG1RE_1LB0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1117_10 : ~halts (TM_from_str "1RB1LE_1LC0RA_---1LD_1LA1RA_0LD0LF_1LB0RG_0RG0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LA_---1RD_1RA1LA_0RD0RF_1RB0LG_0LG0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1117_11 : ~halts (TM_from_str "1RB1LE_1LC0RA_0LG1LD_1LA1RF_0LD1LB_1LD0RB_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LA_0RG1RD_1RA1LF_0RD1RB_1RD0LB_---0RF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1117_12 : ~halts (TM_from_str "1RB1LE_1LC0RA_1LA0LD_0LB1LG_1RF---_---1RG_1RB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LA_1RA0RD_0RB1RG_1LF---_---1LG_1LB0RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1117_13 : ~halts (TM_from_str "1RB1LE_1LC0RA_1LA0LD_1LB1LD_1RA0RF_---1RG_0RE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LA_1RA0RD_1RB1RD_1LA0LF_---1LG_0LE0RG") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1117_14 : ~halts (TM_from_str "1RB1LE_1LC0RA_1LA0LD_1LB1LD_1RA0RF_---1RG_0RE1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LA_1RA0RD_1RB1RD_1LA0LF_---1LG_0LE1LB") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1117_15 : ~halts (TM_from_str "1RB1LE_1LC0RA_1LA1LD_0LC0LF_0LD1LG_0RC0LC_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LA_1RA1RD_0RC0RF_0RD1RG_0LC0RC_---0LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1117_16 : ~halts (TM_from_str "1RB1LE_1LC0RA_1LA1LD_0LC0LF_0LD1LG_0RC0RE_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LA_1RA1RD_0RC0RF_0RD1RG_0LC0LE_---0LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1117_17 : ~halts (TM_from_str "1RB1LE_1LC0RA_1LD0LC_0RA0LA_0RF1LF_---1RG_1RG0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LA_1RD0RC_0LA0RA_0LF1RF_---1LG_1LG0RB") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1117_18 : ~halts (TM_from_str "1RB1LE_1LC0RA_1RC1LD_1LC1LA_0RD0LF_1LA0LG_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LA_1LC1RD_1RC1RA_0LD0RF_1RA0RG_---1RC") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1117_19 : ~halts (TM_from_str "1RB1LE_1LC0RA_1RC1LD_1LC1LA_1RB0LF_1LA0LG_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LA_1LC1RD_1RC1RA_1LB0RF_1RA0RG_---1RC") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1117_20 : ~halts (TM_from_str "1RB1LE_1LC0RA_1RD0LB_0RE0RC_1LF0RG_0LA0LD_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LA_1LD0RB_0LE0LC_1RF0LG_0RA0RD_---1RB") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1117_21 : ~halts (TM_from_str "1RB1LE_1LC0RA_1RF1LD_1RC1RE_0LB0LE_1RB0RG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LA_1LF1RD_1LC1LE_0RB0RE_1LB0LG_0LD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1117_22 : ~halts (TM_from_str "1RB1LE_1LC0RB_1LD0LB_0RA0LC_1RF0RG_---0RE_1RD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LB_1RD0RB_0LA0RC_1LF0LG_---0LE_1LD1RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1117_23 : ~halts (TM_from_str "1RB1LE_1LC0RB_1LD1RC_0RE1LA_1RA1RF_---1RG_1RD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LB_1RD1LC_0LE1RA_1LA1LF_---1LG_1LD0RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1117_24 : ~halts (TM_from_str "1RB1LE_1LC0RC_0RE0LD_0LC0LF_1LA1RF_1LG0LA_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LC_0LE0RD_0RC0RF_1RA1LF_1RG0RA_---1RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
