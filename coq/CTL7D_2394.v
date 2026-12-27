(* CTL7D_2394.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2394) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2394_00 : ~halts (TM_from_str "1RB1RF_1LC0RG_0LE0LD_1LE---_0RA0LB_0RG0RD_0RE1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LG_0RE0RD_1RE---_0LA0RB_0LG0LD_0LE1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2394_01 : ~halts (TM_from_str "1RB1RF_1LC1RA_0LD0LC_1LE0LG_1RF---_1LG1RE_1RB0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LA_0RD0RC_1RE0RG_1LF---_1RG1LE_1LB0LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2394_02 : ~halts (TM_from_str "1RB1RF_1LC1RE_1RF0LD_1RE0LE_0RB1LG_1LF0LA_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LE_1LF0RD_1LE0RE_0LB1RG_1RF0RA_---0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2394_03 : ~halts (TM_from_str "1RB1RF_1LC1RF_---1LD_1LE0LA_1RA1LG_1LC1RE_0LC0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LF_---1RD_1RE0RA_1LA1RG_1RC1LE_0RC0LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2394_04 : ~halts (TM_from_str "1RB1RF_1LC1RG_0RB0LD_1LE0LB_0RA0LC_0RE---_1RE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LG_0LB0RD_1RE0RB_0LA0RC_0LE---_1LE0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2394_05 : ~halts (TM_from_str "1RB1RF_1RC1LE_1LD1RE_1RF1LC_---0LD_0RA1RG_1LA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1RE_1RD1LE_1LF1RC_---0RD_0LA1LG_1RA0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2394_06 : ~halts (TM_from_str "1RB1RG_0LC---_0LF0RD_1LE1RA_1LF0RB_1RA0LE_1LC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC---_0RF0LD_1RE1LA_1RF0LB_1LA0RE_1RC0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2394_07 : ~halts (TM_from_str "1RB1RG_0LC0LD_1RE0LD_0RC1LB_1RF1RD_1LE1RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC0RD_1LE0RD_0LC1RB_1LF1LD_1RE1LG_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2394_08 : ~halts (TM_from_str "1RB1RG_0RC---_0LD1LD_1RE0LC_1LC1RF_1LC1RG_0RA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC---_0RD1RD_1LE0RC_1RC1LF_1RC1LG_0LA1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2394_09 : ~halts (TM_from_str "1RB1RG_0RC0RA_1LD1LC_1LE0LC_1RF0LD_0RB0RE_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0LA_1RD1RC_1RE0RC_1LF0RD_0LB0LE_0LF---") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2394_10 : ~halts (TM_from_str "1RB1RG_0RC1LC_1RD1RE_1LB0LD_0RA1RF_0RB1LD_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC1RC_1LD1LE_1RB0RD_0LA1LF_0LB1RD_1LC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2394_11 : ~halts (TM_from_str "1RB1RG_0RC1RE_1RD1LE_0LC0RA_1RF1LC_1RA1LA_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC1LE_1LD1RE_0RC0LA_1LF1RC_1LA1RA_---0RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2394_12 : ~halts (TM_from_str "1RB1RG_1LC---_1LD0LD_0RE1LE_1RF0LC_1RA1LF_1RD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC---_1RD0RD_0LE1RE_1LF0RC_1LA1RF_1LD0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2394_13 : ~halts (TM_from_str "1RB1RG_1LC0LA_0LE1RD_0RC1LE_1RG0LF_1RD0LD_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RA_0RE1LD_0LC1RE_1LG0RF_1LD0RD_1RB---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2394_14 : ~halts (TM_from_str "1RB1RG_1LC0LB_---1LD_1LE1LD_1RF0LE_1RA1RG_1LA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RB_---1RD_1RE1RD_1LF0RE_1LA1LG_1RA0LE") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2394_15 : ~halts (TM_from_str "1RB1RG_1LC0LC_0LD0LB_1RE0RD_0RF1LC_0RA1RF_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RC_0RD0RB_1LE0LD_0LF1RC_0LA1LF_1LD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2394_16 : ~halts (TM_from_str "1RB1RG_1LC0RA_0LE0LD_0LB0LC_1RE1RF_1RB1RD_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LA_0RE0RD_0RB0RC_1LE1LF_1LB1LD_---0RD") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2394_17 : ~halts (TM_from_str "1RB1RG_1LC0RC_1LF1RD_0RC1LE_---1LA_0LA0LD_0LB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LC_1RF1LD_0LC1RE_---1RA_0RA0RD_0RB0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2394_18 : ~halts (TM_from_str "1RB1RG_1LC0RE_1RF0LD_1RA0LC_1RF1RF_1RA1RB_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LE_1LF0RD_1LA0RC_1LF1LF_1LA1LB_1RE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2394_19 : ~halts (TM_from_str "1RB1RG_1LC1LB_1RD0LB_0LA1RE_0RF1RG_---1RB_0RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RB_1LD0RB_0RA1LE_0LF1LG_---1LB_0LA1LD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2394_20 : ~halts (TM_from_str "1RB1RG_1LC1LF_1RA0LD_1LE0LB_1RD0RA_0RD0RC_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RF_1LA0RD_1RE0RB_1LD0LA_0LD0LC_0LC---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_2394_21 : ~halts (TM_from_str "1RB1RG_1LC1RF_0LA0LD_1RE0RB_0RD---_0RB1RA_1LG0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LF_0RA0RD_1LE0LB_0LD---_0LB1LA_1RG0RC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2394_22 : ~halts (TM_from_str "1RB1RG_1LC1RG_---0LD_1LE0LB_0LF1LE_0RG0LE_0RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LG_---0RD_1RE0RB_0RF1RE_0LG0RE_0LA1LB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2394_23 : ~halts (TM_from_str "1RB1RG_1RC---_1LD1LC_1RF0LE_0LC0LE_1RG1RG_0RD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC---_1RD1RC_1LF0RE_0RC0RE_1LG1LG_0LD1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2394_24 : ~halts (TM_from_str "1RB1RG_1RC0LA_1LD1RF_0LB1LE_1LB0LD_---0RA_1LD1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RA_1RD1LF_0RB1RE_1RB0RD_---0LA_1RD1RC") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
