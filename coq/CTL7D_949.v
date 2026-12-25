(* CTL7D_949.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 949) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_949_00 : ~halts (TM_from_str "1RB1LC_1LA0RC_1RD0LE_1RA1RE_0LA0RF_1RG---_0LD0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LC_1LD0RE_1LA1LE_0RA0LF_1LG---_0RD0LD") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_949_01 : ~halts (TM_from_str "1RB1LC_1LA0RC_1RD0LE_1RA1RE_0LA0RF_1RG---_1LB0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LC_1LD0RE_1LA1LE_0RA0LF_1LG---_1RB0LD") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_949_02 : ~halts (TM_from_str "1RB1LC_1LA0RC_1RD0LE_1RA1RE_0LA0RF_1RG---_1LC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LC_1LD0RE_1LA1LE_0RA0LF_1LG---_1RC0LD") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_949_03 : ~halts (TM_from_str "1RB1LC_1LA0RC_1RD0LF_1RB0RE_0RG1RF_1RC0LC_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LC_1LD0RF_1LB0LE_0LG1LF_1LC0RC_1RF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_949_04 : ~halts (TM_from_str "1RB1LC_1LA0RC_1RD0LF_1RB0RE_0RG1RF_1RC0LC_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LC_1LD0RF_1LB0LE_0LG1LF_1LC0RC_1LD---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_949_05 : ~halts (TM_from_str "1RB1LC_1LA0RC_1RD0LF_1RB0RE_1RG1RF_1RC0LC_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LC_1LD0RF_1LB0LE_1LG1LF_1LC0RC_0RF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_949_06 : ~halts (TM_from_str "1RB1LC_1LA0RC_1RD1LF_1LG1RE_0RF1RB_0LA0RB_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LC_1LD1RF_1RG1LE_0LF1LB_0RA0LB_---1RD") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_949_07 : ~halts (TM_from_str "1RB1LC_1LA0RC_1RD1LF_1RE1RD_0LA1RB_0RG0LA_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LC_1LD1RF_1LE1LD_0RA1LB_0LG0RA_---1LF") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_949_08 : ~halts (TM_from_str "1RB1LC_1LA0RD_0LB---_1RE0RB_1LG0LF_0LE1LE_1LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LD_0RB---_1LE0LB_1RG0RF_0RE1RE_1RA0RE") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_949_09 : ~halts (TM_from_str "1RB1LC_1LA0RD_0LB1LA_1RE1RD_---0RF_1LB1LG_0LF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LD_0RB1RA_1LE1LD_---0LF_1RB1RG_0RF1RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_949_10 : ~halts (TM_from_str "1RB1LC_1LA0RD_0LD0LA_1RE1LF_1RB1RB_1RG0LG_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LD_0RD0RA_1LE1RF_1LB1LB_1LG0RG_---1RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_949_11 : ~halts (TM_from_str "1RB1LC_1LA0RD_0LD0LG_1RE1LA_0RA1RF_0RC0RA_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LD_0RD0RG_1LE1RA_0LA1LF_0LC0LA_1RD---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_949_12 : ~halts (TM_from_str "1RB1LC_1LA0RD_0LD0LG_1RE1LA_1LE1RF_0RC0RA_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LD_0RD0RG_1LE1RA_1RE1LF_0LC0LA_1RD---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_949_13 : ~halts (TM_from_str "1RB1LC_1LA0RD_0LD0RE_0RE0RG_1LF0LB_1LA---_1LE1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LD_0RD0LE_0LE0LG_1RF0RB_1RA---_1RE1LB") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_949_14 : ~halts (TM_from_str "1RB1LC_1LA0RD_1LA0LB_0RG1RE_---0RF_1RG1RF_1RB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LD_1RA0RB_0LG1LE_---0LF_1LG1LF_1LB0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_949_15 : ~halts (TM_from_str "1RB1LC_1LA0RD_1LA0LB_1LF0RE_0RA1RD_0LG0LD_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LD_1RA0RB_1RF0LE_0LA1LD_0RG0RD_---1RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_949_16 : ~halts (TM_from_str "1RB1LC_1LA0RD_1LA0LB_1LF0RE_1LA1RD_0LG0LD_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LD_1RA0RB_1RF0LE_1RA1LD_0RG0RD_---1RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_949_17 : ~halts (TM_from_str "1RB1LC_1LA0RD_1LA0RF_1RA0RE_---0LD_1RC0LG_1LF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LD_1RA0LF_1LA0LE_---0RD_1LC0RG_1RF0RC") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_949_18 : ~halts (TM_from_str "1RB1LC_1LA0RD_1LB0LE_1RE0RE_0RA0LF_1LG0LA_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LD_1RB0RE_1LE0LE_0LA0RF_1RG0RA_1LA---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_949_19 : ~halts (TM_from_str "1RB1LC_1LA0RD_1LB0LF_0LB0RE_0RA1RC_0LG1LF_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LD_1RB0RF_0RB0LE_0LA1LC_0RG1RF_0RA---") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_949_20 : ~halts (TM_from_str "1RB1LC_1LA0RD_1LD0LD_1LE0RF_1LB0LC_0RG1RB_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LD_1RD0RD_1RE0LF_1RB0RC_0LG1LB_---0LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_949_21 : ~halts (TM_from_str "1RB1LC_1LA0RD_1LD0LF_1RB1RE_1RG0LC_0RB0LE_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LD_1RD0RF_1LB1LE_1LG0RC_0LB0RE_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_949_22 : ~halts (TM_from_str "1RB1LC_1LA0RD_1LD0LF_1RB1RE_1RG0LC_0RC0LE_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LD_1RD0RF_1LB1LE_1LG0RC_0LC0RE_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_949_23 : ~halts (TM_from_str "1RB1LC_1LA0RD_1LD1LG_1RB0LE_1RD1LF_---1LD_1LE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LD_1RD1RG_1LB0RE_1LD1RF_---1RD_1RE0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_949_24 : ~halts (TM_from_str "1RB1LC_1LA0RD_1LD1LG_1RE1LF_1RD1RB_0LA---_1RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LD_1RD1RG_1LE1RF_1LD1LB_0RA---_1LE0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
