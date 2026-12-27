(* CTL7D_5748.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5748) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5748_00 : ~halts (TM_from_str "1RB1RB_1RC---_1RD0LF_1RE0RC_1LC0RF_0LC1LG_0RA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC---_1LD0RF_1LE0LC_1RC0LF_0RC1RG_0LA1RD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5748_01 : ~halts (TM_from_str "1RB1RB_1RC0LE_1RD1RG_1LB---_0LC1LF_0RA1RG_1LE0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC0RE_1LD1LG_1RB---_0RC1RF_0LA1LG_1RE0LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5748_02 : ~halts (TM_from_str "1RB1RB_1RC1RF_1LD0RA_1LF1LE_0RG0LC_1RA0LE_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC1LF_1RD0LA_1RF1RE_0LG0RC_1LA0RE_1LE---") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5748_03 : ~halts (TM_from_str "1RB1RC_1LC0RA_0RF1LD_1LA0LE_0LC0RA_1RG---_0RB1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LA_0LF1RD_1RA0RE_0RC0LA_1LG---_0LB1LD") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5748_04 : ~halts (TM_from_str "1RB1RC_1LC0RB_1LD1RA_0RC1LE_0LF0LD_1LB0LG_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LB_1RD1LA_0LC1RE_0RF0RD_1RB0RG_---0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5748_05 : ~halts (TM_from_str "1RB1RC_1LC0RF_1LD0RA_0RE0LB_---1RA_1RE1LG_1RF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LF_1RD0LA_0LE0RB_---1LA_1LE1RG_1LF0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5748_06 : ~halts (TM_from_str "1RB1RC_1LC1LG_1RD0LD_1LB0RE_0RA0LF_1LE0LA_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1RG_1LD0RD_1RB0LE_0LA0RF_1RE0RA_---1RB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5748_07 : ~halts (TM_from_str "1RB1RD_0LB1LC_0LD0RA_0RA1LE_0LF0LG_1RA0LC_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0RB1RC_0RD0LA_0LA1RE_0RF0RG_1LA0RC_0LF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5748_08 : ~halts (TM_from_str "1RB1RD_0LC0RF_1LD1LC_1RA0LE_0RA1LE_---1LG_0LG1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0RC0LF_1RD1RC_1LA0RE_0LA1RE_---1RG_0RG1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5748_09 : ~halts (TM_from_str "1RB1RD_0LC1LG_0LD1LB_0RE1LD_1RF0LD_1RA1RE_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0RC1RG_0RD1RB_0LE1RD_1LF0RD_1LA1LE_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5748_10 : ~halts (TM_from_str "1RB1RD_1LC0LA_0LG0LD_1RA1LE_0LF0LC_1RG0RA_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RA_0RG0RD_1LA1RE_0RF0RC_1LG0LA_0LF---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5748_11 : ~halts (TM_from_str "1RB1RD_1LC0LB_0LD0LB_0RE0LG_1RA0RF_1RD---_1RE1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RB_0RD0RB_0LE0RG_1LA0LF_1LD---_1LE1LF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5748_12 : ~halts (TM_from_str "1RB1RD_1LC0RD_0LC1RA_0RE---_1LF0RG_0LE1RB_0RB1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LD_0RC1LA_0LE---_1RF0LG_0RE1LB_0LB1LD") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5748_13 : ~halts (TM_from_str "1RB1RD_1LC1RA_0RB0LC_1LE1LF_0LB1LE_1RC0LG_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LA_0LB0RC_1RE1RF_0RB1RE_1LC0RG_---0RF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5748_14 : ~halts (TM_from_str "1RB1RD_1LC1RF_1LD0LC_0LE0LE_1LA0RG_1RA0RE_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LF_1RD0RC_0RE0RE_1RA0LG_1LA0LE_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5748_15 : ~halts (TM_from_str "1RB1RD_1RC0LG_1LC1RA_1RE0RB_1RF---_0LB1LG_0RA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RG_1RC1LA_1LE0LB_1LF---_0RB1RG_0LA1RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5748_16 : ~halts (TM_from_str "1RB1RD_1RC0RG_0LD1RA_---0RE_1LF1LB_1LE1RB_0RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0LG_0RD1LA_---0LE_1RF1RB_1RE1LB_0LB0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5748_17 : ~halts (TM_from_str "1RB1RE_0LC0LD_1RA1LB_1LG1LA_---1RF_1LD0RG_1RC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC0RD_1LA1RB_1RG1RA_---1LF_1RD0LG_1LC0LF") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5748_18 : ~halts (TM_from_str "1RB1RE_0LC0LF_1LD1LC_1RE1LB_1LC0RA_1LG1RD_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC0RF_1RD1RC_1LE1RB_1RC0LA_1RG1LD_---1RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5748_19 : ~halts (TM_from_str "1RB1RE_0LC0RE_0LG1LD_0RB0RF_1RA0LA_---1LC_1RB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC0LE_0RG1RD_0LB0LF_1LA0RA_---1RC_1LB0RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5748_20 : ~halts (TM_from_str "1RB1RE_0LC1LD_1LD0LD_0RE1RF_0LF0RA_1LB1RG_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC1RD_1RD0RD_0LE1LF_0RF0LA_1RB1LG_1RC---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5748_21 : ~halts (TM_from_str "1RB1RE_1LC0LG_1LD0LC_1LE1LB_1RF---_0RB0LA_0RE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RG_1RD0RC_1RE1RB_1LF---_0LB0RA_0LE0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5748_22 : ~halts (TM_from_str "1RB1RE_1LC0RA_1LD1LB_0RB1LE_1RF0LB_0RG0LE_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LA_1RD1RB_0LB1RE_1LF0RB_0LG0RE_---0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5748_23 : ~halts (TM_from_str "1RB1RE_1LC0RA_1RA0LD_1LE1LG_1RB0LF_0LC1LB_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LA_1LA0RD_1RE1RG_1LB0RF_0RC1RB_0LB---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5748_24 : ~halts (TM_from_str "1RB1RE_1LC0RG_0LD0LC_0RE0LF_0RF1RF_1LB0RA_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LG_0RD0RC_0LE0RF_0LF1LF_1RB0LA_---0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
