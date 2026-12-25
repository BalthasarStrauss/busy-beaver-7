(* CTL7D_534.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 534) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_534_00 : ~halts (TM_from_str "1RB0RB_1RC0LD_1LB1RD_0LE0LB_1RF0RA_1RE1RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC0RD_1RB1LD_0RE0RB_1LF0LA_1LE1LG_1LA---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_534_01 : ~halts (TM_from_str "1RB0RB_1RC0LD_1LD0LC_1RE1LB_0LF1RF_1RG0RA_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC0RD_1RD0RC_1LE1RB_0RF1LF_1LG0LA_0LC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_534_02 : ~halts (TM_from_str "1RB0RB_1RC0LD_1LD0LC_1RE1LB_0RD1RF_1RG0RA_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC0RD_1RD0RC_1LE1RB_0LD1LF_1LG0LA_0LC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_534_03 : ~halts (TM_from_str "1RB0RB_1RC0LD_1LD0LC_1RE1LB_1RC1RF_1RG0RA_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC0RD_1RD0RC_1LE1RB_1LC1LF_1LG0LA_0LC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_534_04 : ~halts (TM_from_str "1RB0RB_1RC0LD_1RD1LE_1LC1RA_---1LF_0RA0LG_1LD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC0RD_1LD1RE_1RC1LA_---1RF_0LA0RG_1RD0RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_534_05 : ~halts (TM_from_str "1RB0RB_1RC0LE_0RD1RA_1LA0RF_0LB1LE_---1RG_0RB1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC0RE_0LD1LA_1RA0LF_0RB1RE_---1LG_0LB1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_534_06 : ~halts (TM_from_str "1RB0RB_1RC0LE_0RD1RF_1LE---_1LB0LB_0LA0RG_0LG1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC0RE_0LD1LF_1RE---_1RB0RB_0RA0LG_0RG1LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_534_07 : ~halts (TM_from_str "1RB0RB_1RC0LE_0RD1RF_1LE---_1LB0LB_0LA0RG_1LE1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC0RE_0LD1LF_1RE---_1RB0RB_0RA0LG_1RE1LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_534_08 : ~halts (TM_from_str "1RB0RB_1RC0LE_1LD0RA_1LB1LC_1LD0LF_0LG---_0LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC0RE_1RD0LA_1RB1RC_1RD0RF_0RG---_0RA0RE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_534_09 : ~halts (TM_from_str "1RB0RB_1RC0LE_1LD0RC_0RA1LE_1LG1LF_1LB---_0LD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC0RE_1RD0LC_0LA1RE_1RG1RF_1RB---_0RD1RG") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_534_10 : ~halts (TM_from_str "1RB0RB_1RC0LE_1LD1LC_1RF1RE_0RA1LB_1RG0LF_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC0RE_1RD1RC_1LF1LE_0LA1RB_1LG0RF_1LD---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_534_11 : ~halts (TM_from_str "1RB0RB_1RC0LE_1RD1LD_1RE0LC_1RF1LA_1RG---_1LC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC0RE_1LD1RD_1LE0RC_1LF1RA_1LG---_1RC0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_534_12 : ~halts (TM_from_str "1RB0RB_1RC0LF_1LD1RE_0LE0LD_0RF0LA_1RG1LB_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC0RF_1RD1LE_0RE0RD_0LF0RA_1LG1RB_0LB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_534_13 : ~halts (TM_from_str "1RB0RB_1RC0LF_1RD0LC_0LE1LF_1LC1LE_1RG0RA_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC0RF_1LD0RC_0RE1RF_1RC1RE_1LG0LA_1LF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_534_14 : ~halts (TM_from_str "1RB0RB_1RC0LF_1RD1RA_1LE---_0RA1LF_1RG0LG_1RE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC0RF_1LD1LA_1RE---_0LA1RF_1LG0RG_1LE1RG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_534_15 : ~halts (TM_from_str "1RB0RB_1RC0LF_1RD1RG_0LE0LF_1RA1LE_1LF0LE_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC0RF_1LD1LG_0RE0RF_1LA1RE_1RF0RE_1LA---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_534_16 : ~halts (TM_from_str "1RB0RB_1RC0LG_0LD0LE_1RF1LE_1RD1LC_1RG1LG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC0RG_0RD0RE_1LF1RE_1LD1RC_1LG1RG_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_534_17 : ~halts (TM_from_str "1RB0RB_1RC0LG_1LD1RA_1RE0LD_1LF0RC_1LD0LF_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC0RG_1RD1LA_1LE0RD_1RF0LC_1RD0RF_---1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_534_18 : ~halts (TM_from_str "1RB0RB_1RC0LG_1RD0RE_0LE0RF_0LB1LE_1LD0LA_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC0RG_1LD0LE_0RE0LF_0RB1RE_1RD0RA_---1RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_534_19 : ~halts (TM_from_str "1RB0RB_1RC0LG_1RD1RA_0RE0LF_1LF---_1LB1LA_1RF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC0RG_1LD1LA_0LE0RF_1RF---_1RB1RA_1LF0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_534_20 : ~halts (TM_from_str "1RB0RB_1RC0RA_1LD---_0LE0LD_0LF1LG_1RF1LA_0LG1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC0LA_1RD---_0RE0RD_0RF1RG_1LF1RA_0RG1LD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_534_21 : ~halts (TM_from_str "1RB0RB_1RC0RA_1RD0LD_0RE1LC_0LF0RG_1LD---_1RE1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC0LA_1LD0RD_0LE1RC_0RF0LG_1RD---_1LE1RA") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_534_22 : ~halts (TM_from_str "1RB0RB_1RC0RA_1RD0LD_1LE1LC_0RF1LC_---0RG_1RF1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC0LA_1LD0RD_1RE1RC_0LF1RC_---0LG_1LF1RA") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_534_23 : ~halts (TM_from_str "1RB0RB_1RC0RC_1LD1RG_1RA0LE_1LF0LE_1RC0LC_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC0LC_1RD1LG_1LA0RE_1RF0RE_1LC0RC_0LD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_534_24 : ~halts (TM_from_str "1RB0RB_1RC0RC_1RD1LF_1RE---_1LB0RG_1LB0LC_1RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC0LC_1LD1RF_1LE---_1RB0LG_1RB0RC_1LA0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
