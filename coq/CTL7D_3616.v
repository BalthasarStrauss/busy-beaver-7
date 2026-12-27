(* CTL7D_3616.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3616) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3616_00 : ~halts (TM_from_str "1RB0LE_0RC1RG_1RD1RB_1LA---_0RF0LA_1LG1LE_0LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LG_1LD1LB_1RA---_0LF0RA_1RG1RE_0RA0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3616_01 : ~halts (TM_from_str "1RB0LE_1LC0RA_1LD0LC_1RE0LA_0RG0LF_---0RG_1RG0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LA_1RD0RC_1LE0RA_0LG0RF_---0LG_1LG0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3616_02 : ~halts (TM_from_str "1RB0LE_1LC0RA_1RD1RC_1LA0RG_0RF0LA_1LG0LD_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LA_1LD1LC_1RA0LG_0LF0RA_1RG0RD_0LF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3616_03 : ~halts (TM_from_str "1RB0LE_1LC0RB_0LD1LA_1RA0LD_1LF1LA_1LG1RA_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LB_0RD1RA_1LA0RD_1RF1RA_1RG1LA_0LE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3616_04 : ~halts (TM_from_str "1RB0LE_1LC0RC_1LD1LB_1RE1RG_0RG1LF_---0LD_0LA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LC_1RD1RB_1LE1LG_0LG1RF_---0RD_0RA1LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3616_05 : ~halts (TM_from_str "1RB0LE_1LC0RC_1LE1LD_1RE---_0LA1RF_1LA0RG_0RF0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LC_1RE1RD_1LE---_0RA1LF_1RA0LG_0LF0RE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3616_06 : ~halts (TM_from_str "1RB0LE_1LC0RD_0LF1LA_1RE0RE_1LF0RD_0LA0LG_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LD_0RF1RA_1LE0LE_1RF0LD_0RA0RG_1RB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3616_07 : ~halts (TM_from_str "1RB0LE_1LC0RE_0RA1LD_1LA---_0LF0LC_1RC1LG_1RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LE_0LA1RD_1RA---_0RF0RC_1LC1RG_1LA0RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3616_08 : ~halts (TM_from_str "1RB0LE_1LC0RE_1RD0LD_1RA0RG_0RF1RD_0LC1RF_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LE_1LD0RD_1LA0LG_0LF1LD_0RC1LF_0RF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3616_09 : ~halts (TM_from_str "1RB0LE_1LC0RF_0RA1LD_1LE1LC_1RC0LB_1RG1RG_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LF_0LA1RD_1RE1RC_1LC0RB_1LG1LG_---0LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3616_10 : ~halts (TM_from_str "1RB0LE_1LC0RG_1LD0LB_0RE---_1RF0LE_0RA1RA_1LB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LG_1RD0RB_0LE---_1LF0RE_0LA1LA_1RB0LF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3616_11 : ~halts (TM_from_str "1RB0LE_1LC1RC_1LD0LB_1RA1LC_1RG0RF_1RE0LE_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LC_1RD0RB_1LA1RC_1LG0LF_1LE0RE_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3616_12 : ~halts (TM_from_str "1RB0LE_1LC1RD_0LD1LB_1RA1LA_1RC1RF_0RG---_0RE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LD_0RD1RB_1LA1RA_1LC1LF_0LG---_0LE0RC") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3616_13 : ~halts (TM_from_str "1RB0LE_1LC1RF_0LD0LC_1RD0RA_1LC1LE_1RG1RA_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LF_0RD0RC_1LD0LA_1RC1RE_1LG1LA_0LD---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3616_14 : ~halts (TM_from_str "1RB0LE_1LC1RF_0LG0LD_1RE0RA_1LA1RC_0LD1RE_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LF_0RG0RD_1LE0LA_1RA1LC_0RD1LE_---0RB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3616_15 : ~halts (TM_from_str "1RB0LE_1RC---_1RD0RG_0LE0RF_1LF1LD_0LA1LE_0LG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC---_1LD0LG_0RE0LF_1RF1RD_0RA1RE_0RG0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3616_16 : ~halts (TM_from_str "1RB0LE_1RC0LA_1RD0RA_1LB0RG_0LF1LF_0LC1LA_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0RA_1LD0LA_1RB0LG_0RF1RF_0RC1RA_0LF---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3616_17 : ~halts (TM_from_str "1RB0LE_1RC0LB_1RD1RG_1RE1LF_1LF0RD_1RA1LB_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0RB_1LD1LG_1LE1RF_1RF0LD_1LA1RB_---0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3616_18 : ~halts (TM_from_str "1RB0LE_1RC0LC_0RD1RF_1LE0RC_1LA0LD_0RA0RG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0RC_0LD1LF_1RE0LC_1RA0RD_0LA0LG_0RC---") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3616_19 : ~halts (TM_from_str "1RB0LE_1RC0LD_1LD0RF_1LF0LE_---1LB_1RA0LG_1RA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0RD_1RD0LF_1RF0RE_---1RB_1LA0RG_1LA0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3616_20 : ~halts (TM_from_str "1RB0LE_1RC0RA_0RD---_1RE0RD_1LA0LF_0LG0LF_0LD1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LA_0LD---_1LE0LD_1RA0RF_0RG0RF_0RD1LD") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3616_21 : ~halts (TM_from_str "1RB0LE_1RC0RA_0RD0RB_1RE1RG_1LF0RD_1LB0LF_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LA_0LD0LB_1LE1LG_1RF0LD_1RB0RF_0LA---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3616_22 : ~halts (TM_from_str "1RB0LE_1RC0RA_0RD1RE_1RE1RG_1LA0LF_1LE1RC_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LA_0LD1LE_1LE1LG_1RA0RF_1RE1LC_0LC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3616_23 : ~halts (TM_from_str "1RB0LE_1RC0RA_1RD0LG_1LA1RF_1LA0LA_0RG---_1RB1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LA_1LD0RG_1RA1LF_1RA0RA_0LG---_1LB1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3616_24 : ~halts (TM_from_str "1RB0LE_1RC0RA_1RD0RC_1LA0LB_1LA0LF_1LE0RG_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LA_1LD0LC_1RA0RB_1RA0RF_1RE0LG_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
