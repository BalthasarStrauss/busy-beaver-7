(* CTL7D_3597.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3597) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3597_00 : ~halts (TM_from_str "1RB1RA_1LC1RF_0LD0LC_1LE0RG_1RF0LG_1LA0RE_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LF_0RD0RC_1RE0LG_1LF0RG_1RA0LE_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3597_01 : ~halts (TM_from_str "1RB1RA_1LC1RG_1RE0LD_1LC0LC_1RA0RF_1RE0LG_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LG_1LE0RD_1RC0RC_1LA0LF_1LE0RG_0LF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3597_02 : ~halts (TM_from_str "1RB1RA_1RC0LE_1LD0RG_0LE0LD_0RF1LE_1RF1LC_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0RE_1RD0LG_0RE0RD_0LF1RE_1LF1RC_---1LA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3597_03 : ~halts (TM_from_str "1RB1RA_1RC0LG_0RD0LC_1RE1RF_1LC1LE_---0RA_0RC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0RG_0LD0RC_1LE1LF_1RC1RE_---0LA_0LC1RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3597_04 : ~halts (TM_from_str "1RB1RA_1RC0LG_1LD0RA_---1LE_1LA1LF_0LB0LC_0RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0RG_1RD0LA_---1RE_1RA1RF_0RB0RC_0LA1LF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3597_05 : ~halts (TM_from_str "1RB1RA_1RC0RE_0RD---_0LE1RB_1LF1LG_0LB0LE_1LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LE_0LD---_0RE1LB_1RF1RG_0RB0RE_1RA0RG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3597_06 : ~halts (TM_from_str "1RB1RA_1RC0RE_0RD---_1LD1RB_0RA1LF_0LG0LF_1RC1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LE_0LD---_1RD1LB_0LA1RF_0RG0RF_1LC1RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3597_07 : ~halts (TM_from_str "1RB1RA_1RC0RF_1LD1RF_1LE0LD_0LF0LG_1RA0LF_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LF_1RD1LF_1RE0RD_0RF0RG_1LA0RF_---0LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3597_08 : ~halts (TM_from_str "1RB1RA_1RC1RG_1RD0RG_1LE1RF_0LG0LD_1LG---_1RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC1LG_1LD0LG_1RE1LF_0RG0RD_1RG---_1LA0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3597_09 : ~halts (TM_from_str "1RB1RB_0RC0RG_1RD0RF_1LE1LE_1RA1LF_1LE0LD_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_0LC0LG_1LD0LF_1RE1RE_1LA1RF_1RE0RD_---0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3597_10 : ~halts (TM_from_str "1RB1RB_1LC0RG_1LE1LD_0LC0LA_1RF1RB_---1LB_1RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC0LG_1RE1RD_0RC0RA_1LF1LB_---1RB_1LA1LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3597_11 : ~halts (TM_from_str "1RB1RB_1RC0RA_0LD0RB_1LE1LD_1LF0LC_1LG0LE_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC0LA_0RD0LB_1RE1RD_1RF0RC_1RG0RE_1LE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3597_12 : ~halts (TM_from_str "1RB1RB_1RC0RA_1LD0LA_0LF1LE_1LG0LD_1LA1LA_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC0LA_1RD0RA_0RF1RE_1RG0RD_1RA1RA_---1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3597_13 : ~halts (TM_from_str "1RB1RB_1RC0RA_1RD0LA_1LE1RG_1RB0LF_1LE0LE_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC0LA_1LD0RA_1RE1LG_1LB0RF_1RE0RE_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3597_14 : ~halts (TM_from_str "1RB1RB_1RC1RD_1RD---_1LE0RA_1RD0LF_1LG0LE_1LA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC1LD_1LD---_1RE0LA_1LD0RF_1RG0RE_1RA1RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3597_15 : ~halts (TM_from_str "1RB1RB_1RC1RF_1LD0RE_0RA0LE_1LC0LE_1RG0RD_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC1LF_1RD0LE_0LA0RE_1RC0RE_1LG0LD_1RB---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3597_16 : ~halts (TM_from_str "1RB1RC_0LB0RC_1LD0RE_1LE---_0LF1RG_1RA0LE_0RF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RB0LC_1RD0LE_1RE---_0RF1LG_1LA0RE_0LF0RB") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3597_17 : ~halts (TM_from_str "1RB1RC_0LC---_1LC0RD_1LE0RG_1LF0LF_1RA0LE_0LF1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RC---_1RC0LD_1RE0LG_1RF0RF_1LA0RE_0RF1RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3597_18 : ~halts (TM_from_str "1RB1RC_0LC---_1LF0RD_1RE0LF_0LA0RA_0LG1RF_1LD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RC---_1RF0LD_1LE0RF_0RA0LA_0RG1LF_1RD1RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3597_19 : ~halts (TM_from_str "1RB1RC_0LC0RA_1LD0LD_1RE0LB_0RF---_1RG1LG_1LF1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RC0LA_1RD0RD_1LE0RB_0LF---_1LG1RG_1RF1LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3597_20 : ~halts (TM_from_str "1RB1RC_0LC0RA_1LE0RD_1LE1LG_0LF1LD_1LA0RA_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RC0LA_1RE0LD_1RE1RG_0RF1RD_1RA0LA_0RD---") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3597_21 : ~halts (TM_from_str "1RB1RC_0RC0LE_1LD0RA_1LE0LG_1RC1LF_0LD---_1LE0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC0RE_1RD0LA_1RE0RG_1LC1RF_0RD---_1RE0LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3597_22 : ~halts (TM_from_str "1RB1RC_0RC0LG_1LD0RF_1LE0LE_1LB0LA_1RA1LF_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC0RG_1RD0LF_1RE0RE_1RB0RA_1LA1RF_---1LF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3597_23 : ~halts (TM_from_str "1RB1RC_0RC0RF_1LD0RF_1LE1LA_1RF0LD_0RG1RA_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC0LF_1RD0LF_1RE1RA_1LF0RD_0LG1LA_---1RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3597_24 : ~halts (TM_from_str "1RB1RC_1LA0LD_1RC0RB_0RF1LE_1RG1LD_1RE1LA_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA0RD_1LC0LB_0LF1RE_1LG1RD_1LE1RA_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
