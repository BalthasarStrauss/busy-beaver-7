(* CTL7D_6181.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6181) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6181_00 : ~halts (TM_from_str "1RB0LC_0RC1RE_0LD0RG_1LB0LF_0LC1LD_1LA1LE_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1LE_0RD0LG_1RB0RF_0RC1RD_1RA1RE_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6181_01 : ~halts (TM_from_str "1RB0LC_1LA0RE_0LD---_0RD1RE_1LF0RG_1LF1LB_0LA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LE_0RD---_0LD1LE_1RF0LG_1RF1RB_0RA1RA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6181_02 : ~halts (TM_from_str "1RB0LC_1LA0RF_0LD0LG_0RE1LC_0RB0LE_1RB1RE_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LF_0RD0RG_0LE1RC_0LB0RE_1LB1LE_1RA---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6181_03 : ~halts (TM_from_str "1RB0LC_1LC1RE_0RD0LD_0RB1LA_1RA0RF_1RE0RG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LE_0LD0RD_0LB1RA_1LA0LF_1LE0LG_0LD---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6181_04 : ~halts (TM_from_str "1RB0LC_1RC0RA_0LD0RG_1LG1LE_0RE0LF_1LA---_1RB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LA_0RD0LG_1RG1RE_0LE0RF_1RA---_1LB0RA") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6181_05 : ~halts (TM_from_str "1RB0LD_1LC0RE_0LC1LD_1LA0LC_0RB1RF_0RB0RG_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LE_0RC1RD_1RA0RC_0LB1LF_0LB0LG_1RA---") (CPS_LRU_FAR 20000 10000 2 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6181_06 : ~halts (TM_from_str "1RB0LD_1LC1RE_1RA1LC_0RB1LD_0RF1RA_---1RG_0RC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1LE_1LA1RC_0LB1RD_0LF1LA_---1LG_0LC0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6181_07 : ~halts (TM_from_str "1RB0LD_1RC0RD_1LA0RB_0LE0LC_0RA0LF_0LG0RB_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LD_1RA0LB_0RE0RC_0LA0RF_0RG0LB_---0RC") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6181_08 : ~halts (TM_from_str "1RB0LD_1RC1LE_1LA---_0LD1RA_0RF0RE_1RG0LG_1LG0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1RE_1RA---_0RD1LA_0LF0LE_1LG0RG_1RG0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6181_09 : ~halts (TM_from_str "1RB0LD_1RC1LE_1LC1LD_1RF1RA_0RF0RE_0RG0LC_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1RE_1RC1RD_1LF1LA_0LF0LE_0LG0RC_0RB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6181_10 : ~halts (TM_from_str "1RB0LD_1RC1LF_1LC0RD_1LB1LE_0LF---_1LA0RG_1RF0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1RF_1RC0LD_1RB1RE_0RF---_1RA0LG_1LF0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6181_11 : ~halts (TM_from_str "1RB0LD_1RC1RE_0LC1LD_0LE0RB_0RB1LF_0LA0LG_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LE_0RC1RD_0RE0LB_0LB1RF_0RA0RG_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6181_12 : ~halts (TM_from_str "1RB0LE_0LC1LG_1LA0RD_1RC0RE_1LF1LB_1RD1LC_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC1RG_1RA0LD_1LC0LE_1RF1RB_1LD1RC_---0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6181_13 : ~halts (TM_from_str "1RB0LE_0RC1LF_0RD0RB_1RE1LA_1LC0RG_0LF1RD_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1RF_0LD0LB_1LE1RA_1RC0LG_0RF1LD_0LC---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6181_14 : ~halts (TM_from_str "1RB0LE_1LC0RB_1RA0LD_1LA1LF_0LC0RF_0LG0RB_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LB_1LA0RD_1RA1RF_0RC0LF_0RG0LB_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6181_15 : ~halts (TM_from_str "1RB0LE_1LC0RB_1RD0LD_1RA1LE_1LG1LF_1RA0RF_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LB_1LD0RD_1LA1RE_1RG1RF_1LA0LF_0RA---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6181_16 : ~halts (TM_from_str "1RB0LE_1LC0RF_1LG1LD_0LE0LD_0RA1LB_0RD1RF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LF_1RG1RD_0RE0RD_0LA1RB_0LD1LF_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6181_17 : ~halts (TM_from_str "1RB0LE_1RC0RF_1LD1RB_0RD0LA_0RF0LG_1RA---_0LG1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LF_1RD1LB_0LD0RA_0LF0RG_1LA---_0RG1RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6181_18 : ~halts (TM_from_str "1RB0LE_1RC1RD_0RD0RC_1LA1LG_0RE0LF_1LE1RA_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LD_0LD0LC_1RA1RG_0LE0RF_1RE1LA_1RC---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6181_19 : ~halts (TM_from_str "1RB0LF_0LC0RB_1LD1RC_1RE1LB_1LF1RD_1RC0LG_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0LB_1RD1LC_1LE1RB_1RF1LD_1LC0RG_---1RA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6181_20 : ~halts (TM_from_str "1RB0LF_0RC1LA_0RD1RD_1LE---_0LE1RA_1LF0RG_0RB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1RA_0LD1LD_1RE---_0RE1LA_1RF0LG_0LB0LF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6181_21 : ~halts (TM_from_str "1RB0LF_1LC0RB_1RE0LD_1LE---_1LF0LG_0LG1LA_0LC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LB_1LE0RD_1RE---_1RF0RG_0RG1RA_0RC0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6181_22 : ~halts (TM_from_str "1RB0LF_1LC0RD_1RA1LA_1RE0RD_1LF1LB_---0LG_1LB0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LD_1LA1RA_1LE0LD_1RF1RB_---0RG_1RB0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6181_23 : ~halts (TM_from_str "1RB0LF_1LC0RE_1RG1LD_1LA0LG_1RB0LD_1LC1LD_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LE_1LG1RD_1RA0RG_1LB0RD_1RC1RD_---0LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6181_24 : ~halts (TM_from_str "1RB0LF_1LC1RE_0RD0LD_0RE0LC_1RA---_1RA0LG_1RF1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LE_0LD0RD_0LE0RC_1LA---_1LA0RG_1LF1RA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
