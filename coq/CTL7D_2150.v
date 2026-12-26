(* CTL7D_2150.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2150) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2150_00 : ~halts (TM_from_str "1RB1RG_1RC0LB_1LD0RD_1RA0LE_0LF0LF_0RA1LE_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RB_1RD0LD_1LA0RE_0RF0RF_0LA1RE_0LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2150_01 : ~halts (TM_from_str "1RB1RG_1RC0LB_1LD0RD_1RA1LE_0LF1LA_0LD0RB_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RB_1RD0LD_1LA1RE_0RF1RA_0RD0LB_---0LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2150_02 : ~halts (TM_from_str "1RB1RG_1RC0LB_1LD1RA_1RE0LD_1RF0RD_1LB0RB_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RB_1RD1LA_1LE0RD_1LF0LD_1RB0LB_0LC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2150_03 : ~halts (TM_from_str "1RB1RG_1RC0LB_1LD1RE_1LB0LD_1RF0RA_0RD0RF_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RB_1RD1LE_1RB0RD_1LF0LA_0LD0LF_---1LB") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2150_04 : ~halts (TM_from_str "1RB1RG_1RC0LB_1LD1RE_1LB0LD_1RF0RA_0RD1LA_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RB_1RD1LE_1RB0RD_1LF0LA_0LD1RA_---0LF") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2150_05 : ~halts (TM_from_str "1RB1RG_1RC0LB_1RD0RA_0RE0RB_1LF1RF_0LF1LB_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RB_1LD0LA_0LE0LB_1RF1LF_0RF1RB_0RC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2150_06 : ~halts (TM_from_str "1RB1RG_1RC0LB_1RD0RB_1LE1RA_1LF0LE_0LA1LA_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RB_1LD0LB_1RE1LA_1RF0RE_0RA1RA_---1LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2150_07 : ~halts (TM_from_str "1RB1RG_1RC0LC_0LD0LB_1RD0RE_1LF1RA_1RG1LB_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RC_0RD0RB_1LD0LE_1RF1LA_1LG1RB_---1LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2150_08 : ~halts (TM_from_str "1RB1RG_1RC0LC_0LD0RA_---1LE_0LA0LF_0LB0LF_1LG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RC_0RD0LA_---1RE_0RA0RF_0RB0RF_1RG0LC") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2150_09 : ~halts (TM_from_str "1RB1RG_1RC0LC_0LD0RB_---1LE_1RG1LF_1LB1LD_1RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RC_0RD0LB_---1RE_1LG1RF_1RB1RD_1LA0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2150_10 : ~halts (TM_from_str "1RB1RG_1RC0LC_0LD0RB_---1LE_1RG1LF_1LB1LD_1RA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RC_0RD0LB_---1RE_1LG1RF_1RB1RD_1LA1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2150_11 : ~halts (TM_from_str "1RB1RG_1RC0LC_0LD0RD_1RF1LE_1LF1LD_1RA0RB_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RC_0RD0LD_1LF1RE_1RF1RD_1LA0LB_---0LC") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2150_12 : ~halts (TM_from_str "1RB1RG_1RC0LC_0LD1RF_1RB1LE_1RA0LD_1LD---_0LB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RC_0RD1LF_1LB1RE_1LA0RD_1RD---_0RB0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2150_13 : ~halts (TM_from_str "1RB1RG_1RC0LC_0RD0LF_1LE---_1LB0LD_1RE0RG_0RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RC_0LD0RF_1RE---_1RB0RD_1LE0LG_0LA0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2150_14 : ~halts (TM_from_str "1RB1RG_1RC0LC_1LD0RE_1LA1LC_0RF0LC_1RA0LF_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RC_1RD0LE_1RA1RC_0LF0RC_1LA0RF_---0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_2150_15 : ~halts (TM_from_str "1RB1RG_1RC0LC_1LD1LF_1LB1RE_1RA1RD_0RB0RE_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RC_1RD1RF_1RB1LE_1LA1LD_0LB0LE_---0LF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2150_16 : ~halts (TM_from_str "1RB1RG_1RC0LC_1LD1RG_0LE0LD_1RF1LC_1RE---_0RC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RC_1RD1LG_0RE0RD_1LF1RC_1LE---_0LC0LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2150_17 : ~halts (TM_from_str "1RB1RG_1RC0LC_1RD0LB_1RE---_0LF0RA_0LC1LF_1RG0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RC_1LD0RB_1LE---_0RF0LA_0RC1RF_1LG0LF") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2150_18 : ~halts (TM_from_str "1RB1RG_1RC0LC_1RD1LC_1RE0RF_1RF0RA_1LF0LB_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RC_1LD1RC_1LE0LF_1LF0LA_1RF0RB_0LD---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2150_19 : ~halts (TM_from_str "1RB1RG_1RC0LC_1RD1RC_1LE0RA_1RB0LF_1LC0LE_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RC_1LD1LC_1RE0LA_1LB0RF_1RC0RE_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2150_20 : ~halts (TM_from_str "1RB1RG_1RC0LC_1RD1RC_1LE0RA_1RB0LF_1LC0LE_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RC_1LD1LC_1RE0LA_1LB0RF_1RC0RE_1LC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2150_21 : ~halts (TM_from_str "1RB1RG_1RC0LC_1RD1RC_1LE0RA_1RF0LF_1LC0LE_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RC_1LD1LC_1RE0LA_1LF0RF_1RC0RE_0LF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2150_22 : ~halts (TM_from_str "1RB1RG_1RC0LC_1RD1RC_1LE0RA_1RF0LF_1LC0LE_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RC_1LD1LC_1RE0LA_1LF0RF_1RC0RE_1LC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2150_23 : ~halts (TM_from_str "1RB1RG_1RC0LC_1RD1RC_1LE0RA_1RG0LF_1LC0LE_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RC_1LD1LC_1RE0LA_1LG0RF_1RC0RE_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2150_24 : ~halts (TM_from_str "1RB1RG_1RC0LD_0LD---_0LE1LD_1LF0LA_1RA1RE_0RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RD_0RD---_0RE1RD_1RF0RA_1LA1LE_0LA0LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
