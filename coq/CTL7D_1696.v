(* CTL7D_1696.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1696) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1696_00 : ~halts (TM_from_str "1RB0LE_1RC---_1RD0LD_1LD0RE_1RG1LF_0LA0LF_0RF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC---_1LD0RD_1RD0LE_1LG1RF_0RA0RF_0LF0LA") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1696_01 : ~halts (TM_from_str "1RB0LE_1RC---_1RD0LD_1LD0RE_1RG1LF_0LA0LF_0RF0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC---_1LD0RD_1RD0LE_1LG1RF_0RA0RF_0LF0LB") (RWL_mod_FAR 40000 20000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1696_02 : ~halts (TM_from_str "1RB0LE_1RC---_1RD1LF_1LE0RE_1RG1LC_1RA0LC_0RF0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC---_1LD1RF_1RE0LE_1LG1RC_1LA0RC_0LF0LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1696_03 : ~halts (TM_from_str "1RB0LE_1RC0LA_1RD1LE_0LE0RF_1LC1LD_1RG1RD_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0RA_1LD1RE_0RE0LF_1RC1RD_1LG1LD_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1696_04 : ~halts (TM_from_str "1RB0LE_1RC0RA_0RD0RB_1RE0RG_1LF1RE_1LB0LF_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LA_0LD0LB_1LE0LG_1RF1LE_1RB0RF_1RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1696_05 : ~halts (TM_from_str "1RB0LE_1RC0RA_0RD0RF_1LE0LC_1LA0LD_1RG---_1LE0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LA_0LD0LF_1RE0RC_1RA0RD_1LG---_1RE0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1696_06 : ~halts (TM_from_str "1RB0LE_1RC0RA_0RD1RF_1LD0LA_1LA0LA_---0RG_1RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LA_0LD1LF_1RD0RA_1RA0RA_---0LG_1LA0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1696_07 : ~halts (TM_from_str "1RB0LE_1RC0RA_0RD1RG_1LE0RE_1LA0LF_1LD1LE_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LA_0LD1LG_1RE0LE_1RA0RF_1RD1RE_---0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1696_08 : ~halts (TM_from_str "1RB0LE_1RC0RA_1RD1RC_1LA0RF_1LA0LA_0RG---_0LE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LA_1LD1LC_1RA0LF_1RA0RA_0LG---_0RE0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1696_09 : ~halts (TM_from_str "1RB0LE_1RC0RB_1LD0RA_1LA0LD_0RF1LG_0LC1RC_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LB_1RD0LA_1RA0RD_0LF1RG_0RC1LC_1RF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1696_10 : ~halts (TM_from_str "1RB0LE_1RC0RD_1LD0RC_1RB0LA_1LA1LF_0LG1RF_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LD_1RD0LC_1LB0RA_1RA1RF_0RG1LF_---0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1696_11 : ~halts (TM_from_str "1RB0LE_1RC0RF_0RD1RG_1LE0RD_1LA0LD_1RA0RE_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LF_0LD1LG_1RE0LD_1RA0RD_1LA0LE_0LB---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1696_12 : ~halts (TM_from_str "1RB0LE_1RC0RF_1LD0LB_---0LA_1LA0LA_1RG0RC_0LG1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LF_1RD0RB_---0RA_1RA0RA_1LG0LC_0RG1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1696_13 : ~halts (TM_from_str "1RB0LE_1RC0RF_1RD1RF_1LA1RG_1LA0LA_1RB0RC_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LF_1LD1LF_1RA1LG_1RA0RA_1LB0LC_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1696_14 : ~halts (TM_from_str "1RB0LE_1RC0RG_1LD1RF_0LE1LD_0RF0LG_1RC0RA_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LG_1RD1LF_0RE1RD_0LF0RG_1LC0LA_---0RF") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1696_15 : ~halts (TM_from_str "1RB0LE_1RC0RG_1RD0RA_1RE0LF_1LF0RE_0LA1RF_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LG_1LD0LA_1LE0RF_1RF0LE_0RA1LF_1LD---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1696_16 : ~halts (TM_from_str "1RB0LE_1RC0RG_1RD1RC_1LA0RE_0RF0LA_0LD1RB_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LG_1LD1LC_1RA0LE_0LF0RA_0RD1LB_1RE---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1696_17 : ~halts (TM_from_str "1RB0LE_1RC1LD_1LD---_1RG0RE_1RD0LF_1LE0LE_1LF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1RD_1RD---_1LG0LE_1LD0RF_1RE0RE_1RF0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1696_18 : ~halts (TM_from_str "1RB0LE_1RC1LG_1LD0RG_0RE1RD_1LF1RF_0LA0RB_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1RG_1RD0LG_0LE1LD_1RF1LF_0RA0LB_0LF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1696_19 : ~halts (TM_from_str "1RB0LE_1RC1RA_1LD1LB_1RF0LC_---0LC_0RC0RG_1RF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LA_1RD1RB_1LF0RC_---0RC_0LC0LG_1LF0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1696_20 : ~halts (TM_from_str "1RB0LE_1RC1RB_1LD0RG_1LF0LA_1RF0LA_1RB---_0RD1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LB_1RD0LG_1RF0RA_1LF0RA_1LB---_0LD1LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1696_21 : ~halts (TM_from_str "1RB0LE_1RC1RC_0RD0RG_1LE1RA_0LF0RE_1LA0RD_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LC_0LD0LG_1RE1LA_0RF0LE_1RA0LD_---0LD") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1696_22 : ~halts (TM_from_str "1RB0LE_1RC1RD_0RD0RA_1LE1RB_0LF1LG_1LA1LF_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LD_0LD0LA_1RE1LB_0RF1RG_1RA1RF_---1RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1696_23 : ~halts (TM_from_str "1RB0LE_1RC1RD_1LD---_1LE0RB_1LF1LD_0RG1LF_0LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LD_1RD---_1RE0LB_1RF1RD_0LG1RF_0RA0RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1696_24 : ~halts (TM_from_str "1RB0LE_1RC1RD_1RD0RD_1LA0LG_1RF0LA_1RB1RB_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LD_1LD0LD_1RA0RG_1LF0RA_1LB1LB_---0LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
