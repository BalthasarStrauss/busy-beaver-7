(* CTL7D_2763.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2763) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2763_00 : ~halts (TM_from_str "1RB1RA_1RC0LB_1LD0RE_0LA1LD_---1RF_0RA1RG_1RF1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0RB_1RD0LE_0RA1RD_---1LF_0LA1LG_1LF1LD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2763_01 : ~halts (TM_from_str "1RB1RA_1RC0RD_1LD1RD_1LG0LE_---0LF_0LG1LC_1RG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LD_1RD1LD_1RG0RE_---0RF_0RG1RC_1LG0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2763_02 : ~halts (TM_from_str "1RB1RB_0LC1RD_---0RD_1LE0RA_1LF1LF_1LG0LE_1LA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_0RC1LD_---0LD_1RE0LA_1RF1RF_1RG0RE_1RA1RB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2763_03 : ~halts (TM_from_str "1RB1RB_0LC1RD_---1RD_1LE0RA_1RE1LF_1LG0LE_1LA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_0RC1LD_---1LD_1RE0LA_1LE1RF_1RG0RE_1RA1RB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_2763_04 : ~halts (TM_from_str "1RB1RB_0RC0LE_1RD0LD_1LE1RG_0RA0LF_1LC0LF_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_0LC0RE_1LD0RD_1RE1LG_0LA0RF_1RC0RF_0LB---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2763_05 : ~halts (TM_from_str "1RB1RB_0RC0RD_1LA1RE_1LE1RA_0LF---_1RG0LG_1RB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_0LC0LD_1RA1LE_1RE1LA_0RF---_1LG0RG_1LB0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2763_06 : ~halts (TM_from_str "1RB1RB_1LC0LE_0LE0LD_0LB0LC_1RF0RD_0RG---_0RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC0RE_0RE0RD_0RB0RC_1LF0LD_0LG---_0LA1LF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2763_07 : ~halts (TM_from_str "1RB1RB_1LC0RD_1RD0RD_0LE1LD_1RF0LF_0RB1LG_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC0LD_1LD0LD_0RE1RD_1LF0RF_0LB1RG_---1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2763_08 : ~halts (TM_from_str "1RB1RB_1LC1RF_---1LD_1LE0LG_1LA1LB_0LA0RA_1RG1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC1LF_---1RD_1RE0RG_1RA1RB_0RA0LA_1LG1RD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2763_09 : ~halts (TM_from_str "1RB1RB_1RC0LE_1RD---_1LB0RF_0LB1LE_0RE0RG_0LG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC0RE_1LD---_1RB0LF_0RB1RE_0LE0LG_0RG0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2763_10 : ~halts (TM_from_str "1RB1RB_1RC0RA_1LD0LA_1LF1LE_1LG0LD_1LA1LA_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC0LA_1RD0RA_1RF1RE_1RG0RD_1RA1RA_---1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2763_11 : ~halts (TM_from_str "1RB1RB_1RC1LD_1LD0RA_0LG0LE_1LF0LB_1LB0RF_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC1RD_1RD0LA_0RG0RE_1RF0RB_1RB0LF_---0RA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2763_12 : ~halts (TM_from_str "1RB1RB_1RC1LG_1RD0LC_0RE1RA_1LE1RF_---0RG_1LC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC1RG_1LD0RC_0LE1LA_1RE1LF_---0LG_1RC1RG") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2763_13 : ~halts (TM_from_str "1RB1RB_1RC1RG_1LD0LC_---1LE_1LF1LE_1RA0LF_0RF0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC1LG_1RD0RC_---1RE_1RF1RE_1LA0RF_0LF0LF") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2763_14 : ~halts (TM_from_str "1RB1RC_0LA0RA_1LD0RE_1RB1LC_1RD0LF_0LG---_0RC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RA0LA_1RD0LE_1LB1RC_1LD0RF_0RG---_0LC0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2763_15 : ~halts (TM_from_str "1RB1RC_0LC0RA_---1RD_1LE0LG_1RB1LF_1RC0LE_1RA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RC0LA_---1LD_1RE0RG_1LB1RF_1LC0RE_1LA1RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2763_16 : ~halts (TM_from_str "1RB1RC_0LC1RE_1RD1LC_1LA1LB_0RB1LF_---0LG_1RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RC1LE_1LD1RC_1RA1RB_0LB1RF_---0RG_1LE0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2763_17 : ~halts (TM_from_str "1RB1RC_0RC---_0RD1RD_1LE1RA_1LF0LF_0LG0LE_1RG0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC---_0LD1LD_1RE1LA_1RF0RF_0RG0RE_1LG0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2763_18 : ~halts (TM_from_str "1RB1RC_0RC0LG_1LD0RF_1LE0LE_1LB0LA_1RA1LF_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC0RG_1RD0LF_1RE0RE_1RB0RA_1LA1RF_---0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2763_19 : ~halts (TM_from_str "1RB1RC_0RC0RE_1RD0RF_0LD1LA_1LF---_0LG0LF_1RA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC0LE_1LD0LF_0RD1RA_1RF---_0RG0RF_1LA1RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2763_20 : ~halts (TM_from_str "1RB1RC_0RC0RF_1LD1RA_0LE0LG_1LF1LE_1LB0LD_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC0LF_1RD1LA_0RE0RG_1RF1RE_1RB0RD_---0LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2763_21 : ~halts (TM_from_str "1RB1RC_0RC1LF_1LD1RA_1LE0LE_1LB0LA_1LB0LG_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC1RF_1RD1LA_1RE0RE_1RB0RA_1RB0RG_---0LF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2763_22 : ~halts (TM_from_str "1RB1RC_1LA0LF_1LD0RD_1LE0RA_1LF1LG_1RC0LC_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA0RF_1RD0LD_1RE0LA_1RF1RG_1LC0RC_0RB---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2763_23 : ~halts (TM_from_str "1RB1RC_1LA0RA_1RB1LD_0LE1LC_0LA0LF_0RE1LG_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA0LA_1LB1RD_0RE1RC_0RA0RF_0LE1RG_---0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2763_24 : ~halts (TM_from_str "1RB1RC_1LA0RA_1RG1LD_---0RE_0LF1LE_0RB0LC_1LE1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA0LA_1LG1RD_---0LE_0RF1RE_0LB0RC_1RE1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
