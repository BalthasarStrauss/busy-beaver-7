(* CTL7D_1260.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1260) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1260_00 : ~halts (TM_from_str "1RB0LC_1LA1RE_1RD0LA_1RB1RG_1RF0RC_0LE0RB_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LE_1LD0RA_1LB1LG_1LF0LC_0RE0LB_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1260_01 : ~halts (TM_from_str "1RB0LC_1LA1RF_0LD0LG_1LE---_0RB1LC_0RC0RF_1LG1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LF_0RD0RG_1RE---_0LB1RC_0LC0LF_1RG1RD") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1260_02 : ~halts (TM_from_str "1RB0LC_1LA1RG_0RD1LE_1RA1RC_0LF0RD_0LC0LA_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LG_0LD1RE_1LA1LC_0RF0LD_0RC0RA_1LA---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1260_03 : ~halts (TM_from_str "1RB0LC_1LC0RC_1RE1LD_1LB1LF_1RG0LF_---1LA_1LB1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LC_1LE1RD_1RB1RF_1LG0RF_---1RA_1RB1LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1260_04 : ~halts (TM_from_str "1RB0LC_1LC0RD_1LE0LD_0RB1LA_1LA1LF_---1LG_1LC1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LD_1RE0RD_0LB1RA_1RA1RF_---1RG_1RC1RE") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1260_05 : ~halts (TM_from_str "1RB0LC_1LC0RD_1LF1LD_1RE1LA_1LC1RE_1RC0LG_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LD_1RF1RD_1LE1RA_1RC1LE_1LC0RG_---0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1260_06 : ~halts (TM_from_str "1RB0LC_1LC0RE_0LA1LD_1LA0RE_1RD0RF_0LG1RG_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LE_0RA1RD_1RA0LE_1LD0LF_0RG1LG_1LE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1260_07 : ~halts (TM_from_str "1RB0LC_1LC0RE_0LD1RC_1LA1LD_1RG1RF_1LD0RA_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LE_0RD1LC_1RA1RD_1LG1LF_1RD0LA_0RF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1260_08 : ~halts (TM_from_str "1RB0LC_1LC0RE_1LF0LD_1LA0LA_0RB0LA_1LG---_0LD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LE_1RF0RD_1RA0RA_0LB0RA_1RG---_0RD1RG") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1260_09 : ~halts (TM_from_str "1RB0LC_1LC1RA_1RD1LB_0RF0RE_---0LC_1RD1RG_0RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LA_1LD1RB_0LF0LE_---0RC_1LD1LG_0LA1RG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1260_10 : ~halts (TM_from_str "1RB0LC_1LC1RD_1RB1LA_1RE0RB_1RB0LF_1LC1LG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LD_1LB1RA_1LE0LB_1LB0RF_1RC1RG_---0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1260_11 : ~halts (TM_from_str "1RB0LC_1LC1RE_0LG1LD_0RB0RF_0RD1RB_1LA1LF_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LE_0RG1RD_0LB0LF_0LD1LB_1RA1RF_0RF---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1260_12 : ~halts (TM_from_str "1RB0LC_1LC1RF_1RG1LD_0LE1RA_1LA1LE_0RB0LD_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LF_1LG1RD_0RE1LA_1RA1RE_0LB0RD_---0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1260_13 : ~halts (TM_from_str "1RB0LC_1RC0LG_1LD1RB_0LE1LD_1RF1LG_1LC0RA_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0RG_1RD1LB_0RE1RD_1LF1RG_1RC0LA_---1RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1260_14 : ~halts (TM_from_str "1RB0LC_1RC0RA_1LA1RD_0LE0RG_0LF0LE_1RF0RA_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LA_1RA1LD_0RE0LG_0RF0RE_1LF0LA_---1LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1260_15 : ~halts (TM_from_str "1RB0LC_1RC0RA_1LD0RA_---0LE_1LA0LF_1LE1LG_1LF0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LA_1RD0LA_---0RE_1RA0RF_1RE1RG_1RF0RF") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1260_16 : ~halts (TM_from_str "1RB0LC_1RC0RE_1LA1LD_0RA1LF_1RF---_0RG0LF_0RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LE_1RA1RD_0LA1RF_1LF---_0LG0RF_0LA1LD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1260_17 : ~halts (TM_from_str "1RB0LC_1RC0RF_1LD0LG_1LA1LE_1LD1LE_0RB1LA_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LF_1RD0RG_1RA1RE_1RD1RE_0LB1RA_---0RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1260_18 : ~halts (TM_from_str "1RB0LC_1RC0RF_1LD1RA_1LE0LD_1RE0LF_0RD1RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LF_1RD1LA_1RE0RD_1LE0RF_0LD1LG_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1260_19 : ~halts (TM_from_str "1RB0LC_1RC1RF_1LD0RA_1LE1LC_1LA0RF_1RG0LC_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LF_1RD0LA_1RE1RC_1RA0LF_1LG0RC_---1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1260_20 : ~halts (TM_from_str "1RB0LD_0LB1LC_1RD1RG_0RF1LE_---0LC_1LA1RD_0LA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RB1RC_1LD1LG_0LF1RE_---0RC_1RA1LD_0RA1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1260_21 : ~halts (TM_from_str "1RB0LD_0LC1RE_1RG1LD_1RE0LA_1RG1RF_1LF0RB_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC1LE_1LG1RD_1LE0RA_1LG1LF_1RF0LB_1RC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1260_22 : ~halts (TM_from_str "1RB0LD_0RC0RB_1LD0RA_1LE1LF_0LA1LE_1LG0RB_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LB_1RD0LA_1RE1RF_0RA1RE_1RG0LB_1RE---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1260_23 : ~halts (TM_from_str "1RB0LD_0RC0RF_1LD1RF_1LE1RF_1LA0LE_0RA0RG_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LF_1RD1LF_1RE1LF_1RA0RE_0LA0LG_1LB---") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1260_24 : ~halts (TM_from_str "1RB0LD_0RC1LF_1LB1RD_0RE1LG_1LA1RD_0LA1LF_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1RF_1RB1LD_0LE1RG_1RA1LD_0RA1RF_---0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
