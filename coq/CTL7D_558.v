(* CTL7D_558.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 558) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_558_00 : ~halts (TM_from_str "1RB0RC_0LC0RD_1LG0LD_1RE1LB_1RF---_1RA1RF_0LA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC0LD_1RG0RD_1LE1RB_1LF---_1LA1LF_0RA1LG") (RWL_mod_FAR 40000 20000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_558_01 : ~halts (TM_from_str "1RB0RC_0LC0RD_1LG1LD_1RE1LC_---0RF_0RG1RF_1RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC0LD_1RG1RD_1LE1RC_---0LF_0LG1LF_1LA0RC") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_558_02 : ~halts (TM_from_str "1RB0RC_0LC0RE_1LD1LB_1LA0LF_1RB0LF_1LG---_1RA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC0LE_1RD1RB_1RA0RF_1LB0RF_1RG---_1LA0LG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_558_03 : ~halts (TM_from_str "1RB0RC_0LC0RE_1LG1LD_1RE1LC_---0RF_0RG1RF_1RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC0LE_1RG1RD_1LE1RC_---0LF_0LG1LF_1LA0RC") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_558_04 : ~halts (TM_from_str "1RB0RC_0LC0RF_0LE0LD_1LE---_1LA1LC_0RG0RE_1LD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC0LF_0RE0RD_1RE---_1RA1RC_0LG0LE_1RD0LB") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_558_05 : ~halts (TM_from_str "1RB0RC_0LC0RF_0LE1LD_1LB0RE_1LA0LF_1RG0RD_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC0LF_0RE1RD_1RB0LE_1RA0RF_1LG0LD_0LD---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_558_06 : ~halts (TM_from_str "1RB0RC_0LC0RF_1LC0LD_1RE0LE_1RA1LE_0LD1RG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC0LF_1RC0RD_1LE0RE_1LA1RE_0RD1LG_0LD---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_558_07 : ~halts (TM_from_str "1RB0RC_0LC0RF_1LD1RC_1RE0LD_1LE1LB_---0LG_1RG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC0LF_1RD1LC_1LE0RD_1RE1RB_---0RG_1LG0LA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_558_08 : ~halts (TM_from_str "1RB0RC_0LC0RF_1RA0LD_1LC0LE_1LD1LD_1RG---_0RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC0LF_1LA0RD_1RC0RE_1RD1RD_1LG---_0LD0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_558_09 : ~halts (TM_from_str "1RB0RC_0LC0RF_1RE0LD_1LB1LD_0RA1RC_---0RG_1LG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC0LF_1LE0RD_1RB1RD_0LA1LC_---0LG_1RG0RA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_558_10 : ~halts (TM_from_str "1RB0RC_0LC0RF_1RE0LD_1LC0LE_1LD0RA_1RA0RG_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC0LF_1LE0RD_1RC0RE_1RD0LA_1LA0LG_1LB---") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_558_11 : ~halts (TM_from_str "1RB0RC_0LC0RF_1RG1LD_0LE---_0RA1LB_0LD1LE_1LF0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC0LF_1LG1RD_0RE---_0LA1RB_0RD1RE_1RF0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_558_12 : ~halts (TM_from_str "1RB0RC_0LC0RG_---0LD_1RE1LD_1RF0LE_1RA1LA_0RD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC0LG_---0RD_1LE1RD_1LF0RE_1LA1RA_0LD1LG") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_558_13 : ~halts (TM_from_str "1RB0RC_0LC0RG_0LD1LC_1RE0LG_1RF---_1RA0RD_1RF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC0LG_0RD1RC_1LE0RG_1LF---_1LA0LD_1LF0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_558_14 : ~halts (TM_from_str "1RB0RC_0LC0RG_0LE0LD_1RE0RF_1RF1RB_1LC0RA_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC0LG_0RE0RD_1LE0LF_1LF1LB_1RC0LA_0LC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_558_15 : ~halts (TM_from_str "1RB0RC_0LC0RG_1RA0RD_1RE0LE_1LF1LE_1RA1LD_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC0LG_1LA0LD_1LE0RE_1RF1RE_1LA1RD_---0RE") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_558_16 : ~halts (TM_from_str "1RB0RC_0LC0RG_1RD1LC_---1RE_1RA1LF_0LG0LE_1RE0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC0LG_1LD1RC_---1LE_1LA1RF_0RG0RE_1LE0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_558_17 : ~halts (TM_from_str "1RB0RC_0LC0RG_1RE1LD_1LC0LA_1RF1RD_0LC0RB_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC0LG_1LE1RD_1RC0RA_1LF1LD_0RC0LB_---0LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_558_18 : ~halts (TM_from_str "1RB0RC_0LC0RG_1RE1LD_1LC0RF_1LC1RF_0RA0LB_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC0LG_1LE1RD_1RC0LF_1RC1LF_0LA0RB_1LE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_558_19 : ~halts (TM_from_str "1RB0RC_0LC1LB_0LD1LB_1RE1LF_1LF0RG_---1LD_1RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC1RB_0RD1RB_1LE1RF_1RF0LG_---1RD_1LA1LG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_558_20 : ~halts (TM_from_str "1RB0RC_0LC1LB_0RE1LD_1LC1LA_1RG1RF_---0LD_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC1RB_0LE1RD_1RC1RA_1LG1LF_---0RD_0LA1LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_558_21 : ~halts (TM_from_str "1RB0RC_0LC1LB_1LD1LB_1LE0RF_1RD1LG_1RA1RF_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC1RB_1RD1RB_1RE0LF_1LD1RG_1LA1LF_---1RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_558_22 : ~halts (TM_from_str "1RB0RC_0LC1LC_0LD1LC_1RE0LE_0RF0LG_1LA1RE_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC1RC_0RD1RC_1LE0RE_0LF0RG_1RA1LE_---1LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_558_23 : ~halts (TM_from_str "1RB0RC_0LC1LD_1LA0RB_1LC1RE_0RD1LF_---0LG_1RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC1RD_1RA0LB_1RC1LE_0LD1RF_---0RG_1LE0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_558_24 : ~halts (TM_from_str "1RB0RC_0LC1LD_1LE0RD_1LB1RC_1RF0LD_---1RG_0RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC1RD_1RE0LD_1RB1LC_1LF0RD_---1LG_0LA1LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
