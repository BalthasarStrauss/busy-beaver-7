(* CTL7D_5466.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5466) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5466_00 : ~halts (TM_from_str "1RB0LD_1RC1LE_1LA1RG_0LA0LC_1LF0RF_---0RG_1RE1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1RE_1RA1LG_0RA0RC_1RF0LF_---0LG_1LE1LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5466_01 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LA1LC_0RE1LD_1LF1RA_1LD0RG_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LE_1RA1RC_0LE1RD_1RF1LA_1RD0LG_---1LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5466_02 : ~halts (TM_from_str "1RB0LD_1RC1RG_1LA1RB_1RF1LE_0RF0LA_0RA0RB_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LG_1RA1LB_1LF1RE_0LF0RA_0LA0LB_1LC---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5466_03 : ~halts (TM_from_str "1RB0LE_0LC0RF_1LD1LB_0RA1LB_0RD---_0RG1LG_0LB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC0LF_1RD1RB_0LA1RB_0LD---_0LG1RG_0RB1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5466_04 : ~halts (TM_from_str "1RB0LE_0RC---_1LD0RD_0LA1RA_1LF0RG_0RG0LE_0LC0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC---_1RD0LD_0RA1LA_1RF0LG_0LG0RE_0RC0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5466_05 : ~halts (TM_from_str "1RB0LE_0RC---_1LD0RD_0LA1RA_1LF1LD_0RG0LE_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC---_1RD0LD_0RA1LA_1RF1RD_0LG0RE_---0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5466_06 : ~halts (TM_from_str "1RB0LE_0RC---_1LD0RD_0LE1RB_1LF0RB_1RE0LG_0LA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC---_1RD0LD_0RE1LB_1RF0LB_1LE0RG_0RA1RC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5466_07 : ~halts (TM_from_str "1RB0LE_0RC---_1LD0RG_0LA0RB_1LF1LG_0RD0LE_0LA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC---_1RD0LG_0RA0LB_1RF1RG_0LD0RE_0RA1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5466_08 : ~halts (TM_from_str "1RB0LE_0RC0RG_0LD1RF_1LE1LC_1RD0LA_0RB1RE_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LG_0RD1LF_1RE1RC_1LD0RA_0LB1LE_1LF---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5466_09 : ~halts (TM_from_str "1RB0LE_0RC0RG_1LD0RD_0LA1RA_1LF1LD_0RB0LE_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LG_1RD0LD_0RA1LA_1RF1RD_0LB0RE_0RF---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5466_10 : ~halts (TM_from_str "1RB0LE_0RC1LC_1LD0LA_0LE---_0RE1RF_1LB0RG_1LE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1RC_1RD0RA_0RE---_0LE1LF_1RB0LG_1RE0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5466_11 : ~halts (TM_from_str "1RB0LE_0RC1LE_1LD1RB_0RB1LG_1LF0LD_1RB0RA_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1RE_1RD1LB_0LB1RG_1RF0RD_1LB0LA_0RA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5466_12 : ~halts (TM_from_str "1RB0LE_0RC1LF_1LD0RD_0LA1RA_1LA0LB_---0LG_0RG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1RF_1RD0LD_0RA1LA_1RA0RB_---0RG_0LG0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5466_13 : ~halts (TM_from_str "1RB0LE_0RC1LF_1LD0RD_0LA1RA_1LA0LG_0RF0RB_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1RF_1RD0LD_0RA1LA_1RA0RG_0LF0LB_0LC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5466_14 : ~halts (TM_from_str "1RB0LE_0RC1LG_1LD0RD_0LA1RA_1LF1LD_0RF0RB_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1RG_1RD0LD_0RA1LA_1RF1RD_0LF0LB_0RE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5466_15 : ~halts (TM_from_str "1RB0LE_0RC1RA_1LD0RA_1LB1LF_1RF1LC_1LG0LC_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LA_1RD0LA_1RB1RF_1LF1RC_1RG0RC_---1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5466_16 : ~halts (TM_from_str "1RB0LE_0RC1RA_1LD0RE_0LE1LA_0RA1LF_1LG1LE_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LA_1RD0LE_0RE1RA_0LA1RF_1RG1RE_0RC---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5466_17 : ~halts (TM_from_str "1RB0LE_0RC1RA_1LD1LF_0LE0RG_0RA1LC_0RA1LG_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LA_1RD1RF_0RE0LG_0LA1RC_0LA1RG_---1RE") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5466_18 : ~halts (TM_from_str "1RB0LE_0RC1RB_1LD0RA_0LE---_1LF1LC_0LG0LD_0RB1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LB_1RD0LA_0RE---_1RF1RC_0RG0RD_0LB1RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5466_19 : ~halts (TM_from_str "1RB0LE_0RC1RF_0LD1LF_1LE0LG_0LF1RC_0RB0LA_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LF_0RD1RF_1RE0RG_0RF1LC_0LB0RA_0LF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5466_20 : ~halts (TM_from_str "1RB0LE_0RC1RF_1RD---_0LA0RD_1LF0RA_0RB1LG_0RG0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LF_1LD---_0RA0LD_1RF0LA_0LB1RG_0LG0RD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5466_21 : ~halts (TM_from_str "1RB0LE_1LC---_1LF0RD_1RE1RD_0RB0LG_1RC0LA_0RD1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC---_1RF0LD_1LE1LD_0LB0RG_1LC0RA_0LD1RF") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5466_22 : ~halts (TM_from_str "1RB0LE_1LC0LD_0LG1LA_---1RA_0RA1LF_0LB1LC_1RE0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0RD_0RG1RA_---1LA_0LA1RF_0RB1RC_1LE0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5466_23 : ~halts (TM_from_str "1RB0LE_1LC0LF_0LA1LD_1RE0RD_1LB0RD_0LG---_0RB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0RF_0RA1RD_1LE0LD_1RB0LD_0RG---_0LB0RB") (RWL_mod_FAR 20000 10000 2 3200 2 3 3 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5466_24 : ~halts (TM_from_str "1RB0LE_1LC0RA_0RF0LD_1LA0LE_0LC0RA_1LC1RG_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LA_0LF0RD_1RA0RE_0RC0LA_1RC1LG_0LB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
