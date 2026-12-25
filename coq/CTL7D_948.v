(* CTL7D_948.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 948) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_948_00 : ~halts (TM_from_str "1RB1LC_1LA0LD_1LA0LA_0RA1LE_1RF0LA_---1RG_0RF0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0RD_1RA0RA_0LA1RE_1LF0RA_---1LG_0LF0LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_948_01 : ~halts (TM_from_str "1RB1LC_1LA0LD_1LA0LA_1RE1RD_1RB0RF_1RG1RB_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0RD_1RA0RA_1LE1LD_1LB0LF_1LG1LB_---0LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_948_02 : ~halts (TM_from_str "1RB1LC_1LA0LD_1LB1RF_0LC1LE_0RC0RB_0RE0RG_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0RD_1RB1LF_0RC1RE_0LC0LB_0LE0LG_---0LB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_948_03 : ~halts (TM_from_str "1RB1LC_1LA0LD_1LB1RF_0LC1LE_0RC0RB_0RE0RG_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0RD_1RB1LF_0RC1RE_0LC0LB_0LE0LG_---1RD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_948_04 : ~halts (TM_from_str "1RB1LC_1LA0LD_1LB1RF_0LC1LE_0RC0RB_0RE0RG_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0RD_1RB1LF_0RC1RE_0LC0LB_0LE0LG_---1RF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_948_05 : ~halts (TM_from_str "1RB1LC_1LA0LD_1LB1RF_0LC1LE_0RC0RB_0RE0RG_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0RD_1RB1LF_0RC1RE_0LC0LB_0LE0LG_---1LD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_948_06 : ~halts (TM_from_str "1RB1LC_1LA0LD_1LB1RF_0LC1LE_0RC0RB_0RE1RG_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0RD_1RB1LF_0RC1RE_0LC0LB_0LE1LG_---1RB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_948_07 : ~halts (TM_from_str "1RB1LC_1LA0LE_1RD0LA_---1RB_1RF1LB_1RG1RD_0LE0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0RE_1LD0RA_---1LB_1LF1RB_1LG1LD_0RE0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_948_08 : ~halts (TM_from_str "1RB1LC_1LA0LE_1RD0LA_---1RB_1RF1LB_1RG1RD_1LA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0RE_1LD0RA_---1LB_1LF1RB_1LG1LD_1RA0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_948_09 : ~halts (TM_from_str "1RB1LC_1LA0LE_1RD0LA_---1RB_1RF1LB_1RG1RD_1LD0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0RE_1LD0RA_---1LB_1LF1RB_1LG1LD_1RD0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_948_10 : ~halts (TM_from_str "1RB1LC_1LA0LE_1RD0LA_1RE1RB_---1RF_0RG1LG_1LC1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0RE_1LD0RA_1LE1LB_---1LF_0LG1RG_1RC1LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_948_11 : ~halts (TM_from_str "1RB1LC_1LA0LE_1RD0LA_1RG0RE_0LC1RF_1RB0RA_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0RE_1LD0RA_1LG0LE_0RC1LF_1LB0LA_---0RF") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_948_12 : ~halts (TM_from_str "1RB1LC_1LA0LE_1RD0RB_0RG0RC_1LF0LF_1RD0LE_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0RE_1LD0LB_0LG0LC_1RF0RF_1LD0RE_1RE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_948_13 : ~halts (TM_from_str "1RB1LC_1LA0LE_1RD1LF_1RA1RE_1RG0RC_1RD0LA_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0RE_1LD1RF_1LA1LE_1LG0LC_1LD0RA_---0RB") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_948_14 : ~halts (TM_from_str "1RB1LC_1LA0LF_0LD0LB_0RE1LE_1RB0LG_1LA1RD_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0RF_0RD0RB_0LE1RE_1LB0RG_1RA1LD_1LE---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_948_15 : ~halts (TM_from_str "1RB1LC_1LA0LF_0RD---_0RE0LE_1LB0RG_1LE1RD_1RE1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0RF_0LD---_0LE0RE_1RB0LG_1RE1LD_1LE1LD") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_948_16 : ~halts (TM_from_str "1RB1LC_1LA0LG_1LD0LB_0LE0LD_1RE0RF_1LB1RF_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0RG_1RD0RB_0RE0RD_1LE0LF_1RB1LF_---1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_948_17 : ~halts (TM_from_str "1RB1LC_1LA0LG_1LD0LB_1RE0LD_1RE0RF_1LB1RF_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0RG_1RD0RB_1LE0RD_1LE0LF_1RB1LF_---1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_948_18 : ~halts (TM_from_str "1RB1LC_1LA0LG_1LD1LB_0RE0RG_---1RF_0RA1RD_1LC1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0RG_1RD1RB_0LE0LG_---1LF_0LA1LD_1RC1LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_948_19 : ~halts (TM_from_str "1RB1LC_1LA0RC_0RD0LE_1RA0LB_1RF1LC_1RG---_1RF1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LC_0LD0RE_1LA0RB_1LF1RC_1LG---_1LF1LC") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_948_20 : ~halts (TM_from_str "1RB1LC_1LA0RC_0RD1LE_0RG1LE_1RF0LA_0LF1RB_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LC_0LD1RE_0LG1RE_1LF0RA_0RF1LB_1RF---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_948_21 : ~halts (TM_from_str "1RB1LC_1LA0RC_1RA0LD_1RE0LC_1RF---_1RB0RG_0LE1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LC_1LA0RD_1LE0RC_1LF---_1LB0LG_0RE1LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_948_22 : ~halts (TM_from_str "1RB1LC_1LA0RC_1RA0LD_1RE0LC_1RF---_1RB0RG_1RB1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LC_1LA0RD_1LE0RC_1LF---_1LB0LG_1LB1LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_948_23 : ~halts (TM_from_str "1RB1LC_1LA0RC_1RB1RD_1LE0RF_0LB1LF_0RG0LB_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LC_1LB1LD_1RE0LF_0RB1RF_0LG0RB_---0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_948_24 : ~halts (TM_from_str "1RB1LC_1LA0RC_1RD0LE_1LE0LC_1RF0LA_1RG---_0RB1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LC_1LD0RE_1RE0RC_1LF0RA_1LG---_0LB1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
