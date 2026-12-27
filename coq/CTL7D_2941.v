(* CTL7D_2941.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2941) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2941_00 : ~halts (TM_from_str "1RB1LD_1RC0LF_1LA0RE_0LG1LE_1RB0LA_---1RA_1LB1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RF_1RA0LE_0RG1RE_1LB0RA_---1LA_1RB1RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2941_01 : ~halts (TM_from_str "1RB1LD_1RC0RE_1LA0LC_1RB0LB_0RF0LA_0RA1RG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LE_1RA0RC_1LB0RB_0LF0RA_0LA1LG_---0LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2941_02 : ~halts (TM_from_str "1RB1LD_1RC0RF_1LD1RE_1RF1LC_0RB0LE_1RG0RA_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LF_1RD1LE_1LF1RC_0LB0RE_1LG0LA_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2941_03 : ~halts (TM_from_str "1RB1LD_1RC0RG_1LA1LC_0LC1LE_0LF---_1RC1LB_1RF1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LG_1RA1RC_0RC1RE_0RF---_1LC1RB_1LF1LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2941_04 : ~halts (TM_from_str "1RB1LD_1RC1LC_0LA0RC_1LF0LE_1LF0LG_1RC0RB_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1RC_0RA0LC_1RF0RE_1RF0RG_1LC0LB_---0RF") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2941_05 : ~halts (TM_from_str "1RB1LD_1RC1LD_1LB0RF_0RE0LB_---1LF_0LA1RG_1RE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1RD_1RB0LF_0LE0RB_---1RF_0RA1LG_1LE0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2941_06 : ~halts (TM_from_str "1RB1LD_1RC1LD_1LB0RF_0RE0LB_---1LF_0LA1RG_1RE1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1RD_1RB0LF_0LE0RB_---1RF_0RA1LG_1LE1LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2941_07 : ~halts (TM_from_str "1RB1LD_1RC1RB_0LD1RE_1LA1LE_0LG0RF_---1LC_1LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LB_0RD1LE_1RA1RE_0RG0LF_---1RC_1RD0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2941_08 : ~halts (TM_from_str "1RB1LD_1RC1RB_1RD0RB_1RE0LD_1LF0LG_---1LA_0RF0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LB_1LD0LB_1LE0RD_1RF0RG_---1RA_0LF0LG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2941_09 : ~halts (TM_from_str "1RB1LD_1RC1RD_1LA0RE_0LA0LB_0LA1RF_1RG1RC_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LD_1RA0LE_0RA0RB_0RA1LF_1LG1LC_---1LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2941_10 : ~halts (TM_from_str "1RB1LD_1RC1RD_1LA0RE_0LA0LB_1LF1RF_0RG0LC_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LD_1RA0LE_0RA0RB_1RF1LF_0LG0RC_---0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2941_11 : ~halts (TM_from_str "1RB1LD_1RC1RE_0LD1LD_1LA0LA_0RG1RF_0RB1LB_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LE_0RD1RD_1RA0RA_0LG1LF_0LB1RB_---1LD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2941_12 : ~halts (TM_from_str "1RB1LD_1RC1RE_1LD1RG_1LE1LA_1RF0LD_1RB0RB_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LE_1RD1LG_1RE1RA_1LF0RD_1LB0LB_---0RB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2941_13 : ~halts (TM_from_str "1RB1LD_1RC1RG_1LA1LC_0LC1LE_1LF0LA_0RB---_0RB1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LG_1RA1RC_0RC1RE_1RF0RA_0LB---_0LB1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2941_14 : ~halts (TM_from_str "1RB1LD_1RC1RG_1RD0RF_0LE0RE_1LB1LE_---1RA_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LG_1LD0LF_0RE0LE_1RB1RE_---1LA_1LA0RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2941_15 : ~halts (TM_from_str "1RB1LD_1RC1RG_1RD0RF_0LE1LB_1RA1LE_---1RA_0RD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LG_1LD0LF_0RE1RB_1LA1RE_---1LA_0LD0RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2941_16 : ~halts (TM_from_str "1RB1LE_0LB1RC_1LD0RF_---0RA_1LA0RG_1RE1RB_0RC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RB1LC_1RD0LF_---0LA_1RA0LG_1LE1LB_0LC0RE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2941_17 : ~halts (TM_from_str "1RB1LE_0LC---_0RE1RD_1LA1RF_1LF0LA_0RC1LG_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC---_0LE1LD_1RA1LF_1RF0RA_0LC1RG_1LA0RD") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2941_18 : ~halts (TM_from_str "1RB1LE_0LC1RG_---0RD_1LE0LF_0LF0LD_1LA1LB_1LB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC1LG_---0LD_1RE0RF_0RF0RD_1RA1RB_1RB0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2941_19 : ~halts (TM_from_str "1RB1LE_0RC0LC_1RD0RC_1LE1RB_1LA1LF_1LG---_1RD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0RC_1LD0LC_1RE1LB_1RA1RF_1RG---_1LD0RE") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2941_20 : ~halts (TM_from_str "1RB1LE_0RC0LD_1LA1RA_1RA1LD_1RF0LE_0RG---_0RC1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0RD_1RA1LA_1LA1RD_1LF0RE_0LG---_0LC1LE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2941_21 : ~halts (TM_from_str "1RB1LE_0RC0LF_1LD1RB_1LA1LD_0LD1LG_0LA1RA_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0RF_1RD1LB_1RA1RD_0RD1RG_0RA1LA_---0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2941_22 : ~halts (TM_from_str "1RB1LE_0RC0RA_1RD---_0LE0LD_1RE1LF_1LD1RG_1RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LA_1LD---_0RE0RD_1LE1RF_1RD1LG_1LA0LF") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2941_23 : ~halts (TM_from_str "1RB1LE_0RC0RB_1LD0LG_1RA0LD_1LF1LE_1RD---_1LG1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LB_1RD0RG_1LA0RD_1RF1RE_1LD---_1RG1RD") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2941_24 : ~halts (TM_from_str "1RB1LE_0RC0RD_1LD0LD_1RA1RE_0RG0LF_1LB1LF_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LD_1RD0RD_1LA1LE_0LG0RF_1RB1RF_---1RF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
