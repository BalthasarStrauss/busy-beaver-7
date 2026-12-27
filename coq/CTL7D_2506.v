(* CTL7D_2506.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2506) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2506_00 : ~halts (TM_from_str "1RB1LA_1LC1RE_0LA1LD_1RE1LG_---0RF_0LF1RA_0LC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC1LE_0RA1RD_1LE1RG_---0LF_0RF1LA_0RC0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2506_01 : ~halts (TM_from_str "1RB1LA_1LC1RG_---0LD_1RE0LE_0RF1LC_1LG1RE_1RA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC1LG_---0RD_1LE0RE_0LF1RC_1RG1LE_1LA1RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2506_02 : ~halts (TM_from_str "1RB1LA_1LC1RG_0LD0LC_1LE0LG_1RF---_1LA0RE_1RA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC1LG_0RD0RC_1RE0RG_1LF---_1RA0LE_1LA0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2506_03 : ~halts (TM_from_str "1RB1LA_1RC0LD_0RD0RF_1LE0LE_1LF1LG_1RC0LA_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0RD_0LD0LF_1RE0RE_1RF1RG_1LC0RA_---0RA") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2506_04 : ~halts (TM_from_str "1RB1LA_1RC0LD_1LA0RB_1RB0LE_1RD1LF_0LC0LG_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0RD_1RA0LB_1LB0RE_1LD1RF_0RC0RG_---1RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2506_05 : ~halts (TM_from_str "1RB1LA_1RC0LF_1RD1RG_1LE0LA_1RC0LB_1LE0LD_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0RF_1LD1LG_1RE0RA_1LC0RB_1RE0RD_0LE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2506_06 : ~halts (TM_from_str "1RB1LA_1RC0RA_1LD1LC_1RB0LE_1LC0LF_0LB1LG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LA_1RD1RC_1LB0RE_1RC0RF_0RB1RG_---0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2506_07 : ~halts (TM_from_str "1RB1LA_1RC0RA_1LD1RE_1LE0LE_0RF0LD_1LA1RG_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LA_1RD1LE_1RE0RE_0LF0RD_1RA1LG_1LB---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2506_08 : ~halts (TM_from_str "1RB1LA_1RC0RC_1LD0RA_0LE1LE_0RG1LF_1LC---_1RG0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LC_1RD0LA_0RE1RE_0LG1RF_1RC---_1LG0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2506_09 : ~halts (TM_from_str "1RB1LA_1RC1LD_1LD1RE_1RF0LA_0LE0RD_---1RG_1RB1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1RD_1RD1LE_1LF0RA_0RE0LD_---1LG_1LB1RE") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2506_10 : ~halts (TM_from_str "1RB1LA_1RC1LF_1RD0LB_0RE1RF_1LF0LA_0LG0LC_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1RF_1LD0RB_0LE1LF_1RF0RA_0RG0RC_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2506_11 : ~halts (TM_from_str "1RB1LA_1RC1RE_0RD0LF_1LD0LA_0RC0RG_1RA0LA_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1LE_0LD0RF_1RD0RA_0LC0LG_1LA0RA_---0RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2506_12 : ~halts (TM_from_str "1RB1LB_0LC0LA_1LG1LD_1RE1LA_---1LF_1RG1RF_1RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RC0RA_1RG1RD_1LE1RA_---1RF_1LG1LF_1LA0LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2506_13 : ~halts (TM_from_str "1RB1LB_0LC0LE_1RA1LD_0LC1LC_---0RF_1RG0LD_1RB1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RC0RE_1LA1RD_0RC1RC_---0LF_1LG0RD_1LB1LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2506_14 : ~halts (TM_from_str "1RB1LB_0RC0LF_1LD1RE_0LA0RD_1RD---_0LG0LB_0RD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0RF_1RD1LE_0RA0LD_1LD---_0RG0RB_0LD0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2506_15 : ~halts (TM_from_str "1RB1LB_1LB0LC_1LD0LF_1RE1LD_1LA0RD_---0LG_1RC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RB0RC_1RD0RF_1LE1RD_1RA0LD_---0RG_1LC1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2506_16 : ~halts (TM_from_str "1RB1LB_1LC0LD_1LA0LC_0RF1RE_1LE0RB_1RG---_0LA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0RD_1RA0RC_0LF1LE_1RE0LB_1LG---_0RA0LD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2506_17 : ~halts (TM_from_str "1RB1LB_1LC0LG_---1LD_1LE0LF_0RF1RF_0LA1RE_0LE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0RG_---1RD_1RE0RF_0LF1LF_0RA1LE_0RE1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2506_18 : ~halts (TM_from_str "1RB1LB_1LC1RD_---1LD_1LE0LG_1RF1LF_0RA1RB_1LD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC1LD_---1RD_1RE0RG_1LF1RF_0LA1LB_1RD0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2506_19 : ~halts (TM_from_str "1RB1LB_1RC0LD_1LB1LF_1RE0LB_1LA---_1RD1RG_0RC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0RD_1RB1RF_1LE0RB_1RA---_1LD1LG_0LC0LF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2506_20 : ~halts (TM_from_str "1RB1LB_1RC0LE_1RD0RF_1LB0LD_---1LF_1LG1RG_0RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0RE_1LD0LF_1RB0RD_---1RF_1RG1LG_0LA1LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_2506_21 : ~halts (TM_from_str "1RB1LB_1RC0LF_1RD0RA_1LE1LB_1RG0LB_1RE1LF_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0RF_1LD0LA_1RE1RB_1LG0RB_1LE1RF_0LC---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2506_22 : ~halts (TM_from_str "1RB1LC_0LA0LD_1LA0LA_0RE1RD_1RG1RF_0RB1RD_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA0RD_1RA0RA_0LE1LD_1LG1LF_0LB1LD_1RA---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2506_23 : ~halts (TM_from_str "1RB1LC_0LA0LG_1LD1LB_0LE0LD_1RE0RF_1LA1RF_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA0RG_1RD1RB_0RE0RD_1LE0LF_1RA1LF_---1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2506_24 : ~halts (TM_from_str "1RB1LC_0LA0RE_0LD1LF_1LA0LD_1LA1RE_0LG0LA_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA0LE_0RD1RF_1RA0RD_1RA1LE_0RG0RA_---1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
