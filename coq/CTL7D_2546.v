(* CTL7D_2546.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2546) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2546_00 : ~halts (TM_from_str "1RB1RB_1LC0RG_1RE0LD_1LC0LC_1RA0RF_1RE0LF_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC0LG_1LE0RD_1RC0RC_1LA0LF_1LE0RF_0LA---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2546_01 : ~halts (TM_from_str "1RB1RB_1LC1RE_0RA0LD_1LE1LF_0RF0RC_1LB0RG_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC1LE_0LA0RD_1RE1RF_0LF0LC_1RB0LG_1RF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2546_02 : ~halts (TM_from_str "1RB1RB_1RC0RA_0LD1LB_---1LE_1LF1LE_0RG0LC_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC0LA_0RD1RB_---1RE_1RF1RE_0LG0RC_0LA1LG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2546_03 : ~halts (TM_from_str "1RB1RB_1RC0RA_1LD0RC_1LG0LE_1LD1RF_0RE---_1LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC0LA_1RD0LC_1RG0RE_1RD1LF_0LE---_1RA0RD") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2546_04 : ~halts (TM_from_str "1RB1RB_1RC0RG_1LD1LF_1LA1LE_0LD0LA_---1LD_0RF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC0LG_1RD1RF_1RA1RE_0RD0RA_---1RD_0LF1LA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2546_05 : ~halts (TM_from_str "1RB1RB_1RC1LE_0LD0LC_0RF1LB_0LB1LG_1RD0RA_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC1RE_0RD0RC_0LF1RB_0RB1RG_1LD0LA_1LF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2546_06 : ~halts (TM_from_str "1RB1RC_0LA0LD_1RD---_1RE1RD_1LF0RA_0RB0LG_1LD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RA0RD_1LD---_1LE1LD_1RF0LA_0LB0RG_1RD0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2546_07 : ~halts (TM_from_str "1RB1RC_0LA0RG_1LD0LD_1RE0LC_1RA0RF_1RE0LD_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RA0LG_1RD0RD_1LE0RC_1LA0LF_1LE0RD_0LA---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2546_08 : ~halts (TM_from_str "1RB1RC_0LA1RE_1RD---_1RE1RD_1LF0RA_1RB0LG_1LD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RA1LE_1LD---_1LE1LD_1RF0LA_1LB0RG_1RD0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2546_09 : ~halts (TM_from_str "1RB1RC_0LC---_1LC0RD_1LE1RA_1LF0LF_1RG0LE_1LG1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RC---_1RC0LD_1RE1LA_1RF0RF_1LG0RE_1RG1LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2546_10 : ~halts (TM_from_str "1RB1RC_0LC0RE_1RE1LD_1LA0LF_1RA1LE_1LG0LC_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RC0LE_1LE1RD_1RA0RF_1LA1RE_1RG0RC_---1RE") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2546_11 : ~halts (TM_from_str "1RB1RC_0RC0RF_1RD0LA_1RE0RA_1LF0RG_1LB0LE_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC0LF_1LD0RA_1LE0LA_1RF0LG_1RB0RE_1RE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2546_12 : ~halts (TM_from_str "1RB1RC_0RC0RG_1LD0RD_0LE0LF_0RF1LD_1RA0LD_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC0LG_1RD0LD_0RE0RF_0LF1RD_1LA0RD_0RC---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2546_13 : ~halts (TM_from_str "1RB1RC_0RC1RE_1LD0RA_0LE1RA_1LG1RF_0LG---_0RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC1LE_1RD0LA_0RE1LA_1RG1LF_0RG---_0LA0RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2546_14 : ~halts (TM_from_str "1RB1RC_1LA1LE_1LB0RD_1RC1LD_1LF0LG_---1RB_1LD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1RE_1RB0LD_1LC1RD_1RF0RG_---1LB_1RD0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2546_15 : ~halts (TM_from_str "1RB1RC_1LC---_0RG0LD_1LE0LA_0LF0RF_1RC0LG_0RA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC---_0LG0RD_1RE0RA_0RF0LF_1LC0RG_0LA1LC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2546_16 : ~halts (TM_from_str "1RB1RC_1LC---_1LF1RD_0RC1RE_0LF0RA_0LG1LE_1LD1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC---_1RF1LD_0LC1LE_0RF0LA_0RG1RE_1RD1RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2546_17 : ~halts (TM_from_str "1RB1RC_1LC---_1LF1RD_0RC1RE_0LF0RA_0LG1LE_1RD1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC---_1RF1LD_0LC1LE_0RF0LA_0RG1RE_1LD1RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2546_18 : ~halts (TM_from_str "1RB1RC_1LC0LA_1LD0LB_1RE1LB_1RG1RF_1LA0RE_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0RA_1RD0RB_1LE1RB_1LG1LF_1RA0LE_---0LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2546_19 : ~halts (TM_from_str "1RB1RC_1LC0RE_1LD0LB_1RA1LC_1RA1RF_0RG1RF_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LE_1RD0RB_1LA1RC_1LA1LF_0LG1LF_---0LC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2546_20 : ~halts (TM_from_str "1RB1RC_1LC1LD_1RA0LD_1RE1LB_0LF0RG_0RB0LE_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1RD_1LA0RD_1LE1RB_0RF0LG_0LB0RE_---0LF") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2546_21 : ~halts (TM_from_str "1RB1RC_1LC1LE_0RG0RD_---0LE_1LF1RA_0RE0LB_1RF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1RE_0LG0LD_---0RE_1RF1LA_0LE0RB_1LF1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2546_22 : ~halts (TM_from_str "1RB1RC_1LC1LG_1RD1RA_1LE0RF_0LB0LE_0RA---_0LC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1RG_1LD1LA_1RE0LF_0RB0RE_0LA---_0RC1RG") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2546_23 : ~halts (TM_from_str "1RB1RC_1LC1RB_0LA0LD_1RE0LD_0RF1RG_0RB1RD_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1LB_0RA0RD_1LE0RD_0LF1LG_0LB1LD_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2546_24 : ~halts (TM_from_str "1RB1RC_1LC1RE_1LF0LD_1RE0LE_0RB1LG_0RF0LA_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1LE_1RF0RD_1LE0RE_0LB1RG_0LF0RA_---0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
