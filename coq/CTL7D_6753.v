(* CTL7D_6753.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6753) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6753_00 : ~halts (TM_from_str "1RB1RA_1RC1RE_1LD1RF_0RF1LE_0RA0LC_0LG1RD_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC1LE_1RD1LF_0LF1RE_0LA0RC_0RG1LD_---1RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6753_01 : ~halts (TM_from_str "1RB1RA_1RC1RG_1LD0LF_1RF0LE_1RG0LD_0RC1LA_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC1LG_1RD0RF_1LF0RE_1LG0RD_0LC1RA_0LE---") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6753_02 : ~halts (TM_from_str "1RB1RB_1LA1RC_1LD0LG_1LE1LD_1RF0LC_1LB1RF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RA1LC_1RD0RG_1RE1RD_1LF0RC_1RB1LF_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6753_03 : ~halts (TM_from_str "1RB1RB_1LA1RC_1LD1LG_1LE1LD_1RF0LC_1LB1RF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RA1LC_1RD1RG_1RE1RD_1LF0RC_1RB1LF_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6753_04 : ~halts (TM_from_str "1RB1RB_1LC0LE_1LD1LC_1RE0LB_1RD0RF_1RA1RG_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC0RE_1RD1RC_1LE0RB_1LD0LF_1LA1LG_---1RB") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6753_05 : ~halts (TM_from_str "1RB1RB_1LC0LE_1LD1LC_1RE1LF_0RA1RE_0LC0LG_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC0RE_1RD1RC_1LE1RF_0LA1LE_0RC0RG_---1RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6753_06 : ~halts (TM_from_str "1RB1RB_1LC0LE_1LD1LC_1RE1LG_---1RF_0RA1RF_0LC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC0RE_1RD1RC_1LE1RG_---1LF_0LA1LF_0RC1RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6753_07 : ~halts (TM_from_str "1RB1RB_1LC0LG_1LD1LC_1RE1LF_0RA1RE_0LC1LB_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC0RG_1RD1RC_1LE1RF_0LA1LE_0RC1RB_---1LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6753_08 : ~halts (TM_from_str "1RB1RB_1LC0RA_---1LD_1LE1LD_1RF1LG_1LA1RF_0LD1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC0LA_---1RD_1RE1RD_1LF1RG_1RA1LF_0RD1RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6753_09 : ~halts (TM_from_str "1RB1RB_1LC0RA_---1RD_1LE1LD_1RF1LG_0RA1RF_0LD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC0LA_---1LD_1RE1RD_1LF1RG_0LA1LF_0RD0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6753_10 : ~halts (TM_from_str "1RB1RB_1LC0RA_---1RD_1LE1LD_1RF1LG_1LA1RF_0LD1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC0LA_---1LD_1RE1RD_1LF1RG_1RA1LF_0RD1RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6753_11 : ~halts (TM_from_str "1RB1RB_1LC0RA_1LD1LC_1RE1LF_1LA1RE_0LC1LG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC0LA_1RD1RC_1LE1RF_1RA1LE_0RC1RG_---0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6753_12 : ~halts (TM_from_str "1RB1RB_1LC0RC_1LD0RB_1LE1LF_1RA0LF_0RB0LG_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC0LC_1RD0LB_1RE1RF_1LA0RF_0LB0RG_1RB---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6753_13 : ~halts (TM_from_str "1RB1RB_1RC0LA_1LD0LF_1LE1LD_1RF0LC_0LG1RF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC0RA_1RD0RF_1RE1RD_1LF0RC_0RG1LF_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6753_14 : ~halts (TM_from_str "1RB1RB_1RC0LF_0LD0LB_1LE1LD_1RF0LC_---1RG_0RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC0RF_0RD0RB_1RE1RD_1LF0RC_---1LG_0LA1LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6753_15 : ~halts (TM_from_str "1RB1RB_1RC0LF_0LD0LG_1LE1LD_1RF0LC_0RA1RF_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC0RF_0RD0RG_1RE1RD_1LF0RC_0LA1LF_---0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6753_16 : ~halts (TM_from_str "1RB1RB_1RC0LF_0LD0LG_1LE1LD_1RF0LC_0RA1RF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC0RF_0RD0RG_1RE1RD_1LF0RC_0LA1LF_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6753_17 : ~halts (TM_from_str "1RB1RB_1RC0LF_0LD1LG_1LE1LD_1RF0LC_0RA1RF_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC0RF_0RD1RG_1RE1RD_1LF0RC_0LA1LF_---0LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6753_18 : ~halts (TM_from_str "1RB1RB_1RC0RA_0LD0LB_1LE1LD_1RF0LC_---1RG_1LA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC0LA_0RD0RB_1RE1RD_1LF0RC_---1LG_1RA1LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6753_19 : ~halts (TM_from_str "1RB1RB_1RC1RC_1LD0LG_1LE1LD_1RF0LC_1LG1RF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC1LC_1RD0RG_1RE1RD_1LF0RC_1RG1LF_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6753_20 : ~halts (TM_from_str "1RB1RB_1RC1RC_1LD1LG_1LE1LD_1RF0LC_1LG1RF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC1LC_1RD1RG_1RE1RD_1LF0RC_1RG1LF_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6753_21 : ~halts (TM_from_str "1RB1RB_1RC1RF_1LD1RA_0LE1LD_0RA0LF_0LG0RC_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC1LF_1RD1LA_0RE1RD_0LA0RF_0RG0LC_---0RC") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6753_22 : ~halts (TM_from_str "1RB1RC_0LA0LC_0RD1RE_1RE0LA_1LF0RA_---1LG_1LB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RA0RC_0LD1LE_1LE0RA_1RF0LA_---1RG_1RB0RE") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6753_23 : ~halts (TM_from_str "1RB1RC_0LC---_1LE0RD_0LC1RF_1LF0LG_1RG0RG_1RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RC---_1RE0LD_0RC1LF_1RF0RG_1LG0LG_1LA1RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6753_24 : ~halts (TM_from_str "1RB1RC_0LC0LB_1LE0RD_0RE0LD_1RF1LG_1LB0RA_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RC0RB_1RE0LD_0LE0RD_1LF1RG_1RB0LA_0RE---") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
