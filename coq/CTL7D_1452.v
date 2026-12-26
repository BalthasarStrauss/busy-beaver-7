(* CTL7D_1452.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1452) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1452_00 : ~halts (TM_from_str "1RB0RB_0LC1LC_0LD1LC_1RE0LE_0RF0LG_1LA0RC_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0RC1RC_0RD1RC_1LE0RE_0LF0RG_1RA0LC_---1LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1452_01 : ~halts (TM_from_str "1RB0RB_0RC0LG_1LD0RD_0LE0LF_1RA1LF_1RD0LD_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC0RG_1RD0LD_0RE0RF_1LA1RF_1LD0RD_---1LE") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1452_02 : ~halts (TM_from_str "1RB0RB_0RC1RF_1LD0LC_1LE1RD_0RA1LA_0RG0LC_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC1LF_1RD0RC_1RE1LD_0LA1RA_0LG0RC_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1452_03 : ~halts (TM_from_str "1RB0RB_1LC0LD_1LA1LD_1RE0LA_1LD1RF_---0RG_1RE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0RD_1RA1RD_1LE0RA_1RD1LF_---0LG_1LE0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1452_04 : ~halts (TM_from_str "1RB0RB_1LC0LF_0LA0LD_1RE0LE_0RB1LG_0RD1LC_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0RF_0RA0RD_1LE0RE_0LB1RG_0LD1RC_---1LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1452_05 : ~halts (TM_from_str "1RB0RB_1LC0LF_0LE0LD_0LE0LB_1RA0LG_0RE0RF_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0RF_0RE0RD_0RE0RB_1LA0RG_0LE0LF_0RF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1452_06 : ~halts (TM_from_str "1RB0RB_1LC0LG_0RF0LD_1LE0LA_0LB1LG_1RD1RC_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0RG_0LF0RD_1RE0RA_0RB1RG_1LD1LC_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1452_07 : ~halts (TM_from_str "1RB0RB_1LC0LG_1RD1LB_1RF0RE_1LB1RD_1RA---_0RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0RG_1LD1RB_1LF0LE_1RB1LD_1LA---_0LA0RC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1452_08 : ~halts (TM_from_str "1RB0RB_1LC0RC_1RE0LD_0RB0LC_1RA1RF_0RG1LA_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0LC_1LE0RD_0LB0RC_1LA1LF_0LG1RA_0RB---") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1452_09 : ~halts (TM_from_str "1RB0RB_1LC0RF_0LA0LD_1RE0LE_0RB1LG_0LD0LA_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0LF_0RA0RD_1LE0RE_0LB1RG_0RD0RA_---0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1452_10 : ~halts (TM_from_str "1RB0RB_1LC0RF_0LD0LC_0LE0LA_1LF1RA_1RG---_1LC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0LF_0RD0RC_0RE0RA_1RF1LA_1LG---_1RC0LE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1452_11 : ~halts (TM_from_str "1RB0RB_1LC1RA_1RF0LD_1LE0LC_1LB---_1LG0RB_0LB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LA_1LF0RD_1RE0RC_1RB---_1RG0LB_0RB0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1452_12 : ~halts (TM_from_str "1RB0RB_1LC1RD_0LA1RD_0RB1LE_---0LF_1RG0LD_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LD_0RA1LD_0LB1RE_---0RF_1LG0RD_0RB---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1452_13 : ~halts (TM_from_str "1RB0RB_1LC1RD_1LG1RD_0RB1LE_---0LF_1RD0LD_1LD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LD_1RG1LD_0LB1RE_---0RF_1LD0RD_1RD0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1452_14 : ~halts (TM_from_str "1RB0RB_1LC1RE_---1LD_1RA0LE_1RF0LD_1RA0RG_0LD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LE_---1RD_1LA0RE_1LF0RD_1LA0LG_0RD1RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1452_15 : ~halts (TM_from_str "1RB0RB_1LC1RE_1LF0LD_1RE0LE_0RB1LG_1RE0LA_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LE_1RF0RD_1LE0RE_0LB1RG_1LE0RA_---0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1452_16 : ~halts (TM_from_str "1RB0RB_1LC1RF_0LA0LD_1RE0LF_0RE1RF_0RB1LG_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LF_0RA0RD_1LE0RF_0LE1LF_0LB1RG_---0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1452_17 : ~halts (TM_from_str "1RB0RB_1LC1RF_1RE0LD_1LC0LG_0LB0RC_1RA---_1LD1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LF_1LE0RD_1RC0RG_0RB0LC_1LA---_1RD1RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1452_18 : ~halts (TM_from_str "1RB0RB_1RC0LB_1RD---_1RE0RG_1LF0RA_0LB1LF_1RE0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC0RB_1LD---_1LE0LG_1RF0LA_0RB1RF_1LE0LF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1452_19 : ~halts (TM_from_str "1RB0RB_1RC0LB_1RD0RB_1LE1RG_1LF0LE_0LA1LA_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC0RB_1LD0LB_1RE1LG_1RF0RE_0RA1RA_0LF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1452_20 : ~halts (TM_from_str "1RB0RB_1RC0LG_1RD0LF_0RE1RA_1LF1RC_0LB1LC_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC0RG_1LD0RF_0LE1LA_1RF1LC_0RB1RC_---1RF") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1452_21 : ~halts (TM_from_str "1RB0RB_1RC0RG_1LD0LE_---0RC_1RF0LF_1RG1LE_1LC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC0LG_1RD0RE_---0LC_1LF0RF_1LG1RE_1RC1LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1452_22 : ~halts (TM_from_str "1RB0RB_1RC1LE_1LD0RA_---1LC_0LF1RA_1LG0LF_1RE0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC1RE_1RD0LA_---1RC_0RF1LA_1RG0RF_1LE0LB") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1452_23 : ~halts (TM_from_str "1RB0RB_1RC1LG_1LD1RA_1RE0LD_1LF0RC_1LD0LF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC1RG_1RD1LA_1LE0RD_1RF0LC_1RD0RF_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1452_24 : ~halts (TM_from_str "1RB0RB_1RC1LG_1RD---_1LE1RB_1LF0LE_1LG1LG_1RA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC1RG_1LD---_1RE1LB_1RF0RE_1RG1RG_1LA1RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
