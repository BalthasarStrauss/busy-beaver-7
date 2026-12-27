(* CTL7D_3122.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3122) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3122_00 : ~halts (TM_from_str "1RB0RF_1RC0RG_1RD1LD_1LE0RE_1LF0LE_1RA0LD_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LG_1LD1RD_1RE0LE_1RF0RE_1LA0RD_1RB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3122_01 : ~halts (TM_from_str "1RB0RF_1RC1LC_0LD1RA_---0LE_1LB1LE_0RE1RG_0RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1RC_0RD1LA_---0RE_1RB1RE_0LE1LG_0LA0LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3122_02 : ~halts (TM_from_str "1RB0RF_1RC1RA_1LD0LG_0RB1LE_---0LC_1RB0LA_1LA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1LA_1RD0RG_0LB1RE_---0RC_1LB0RA_1RA1RC") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3122_03 : ~halts (TM_from_str "1RB0RF_1RC1RA_1RD---_0LE1LD_0RE1LF_1RA0LG_1RD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1LA_1LD---_0RE1RD_0LE1RF_1LA0RG_1LD1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3122_04 : ~halts (TM_from_str "1RB0RG_0LB0LC_1RD0LE_1RE---_1LF0RA_0LC1LE_0RD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RB0RC_1LD0RE_1LE---_1RF0LA_0RC1RE_0LD1LA") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3122_05 : ~halts (TM_from_str "1RB0RG_0LC---_0LD1LC_1RE0LE_1RF1LA_1LC0LA_1RE1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC---_0RD1RC_1LE0RE_1LF1RA_1RC0RA_1LE1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3122_06 : ~halts (TM_from_str "1RB0RG_0LC0RC_1RF0RD_1LE0RE_0LF1LD_1RA0LD_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC0LC_1LF0LD_1RE0LE_0RF1RD_1LA0RD_---0LD") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3122_07 : ~halts (TM_from_str "1RB0RG_0LC0RD_---1RD_1LE1RF_0LA1LA_0RD0LC_0LF0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC0LD_---1LD_1RE1LF_0RA1RA_0LD0RC_0RF0RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3122_08 : ~halts (TM_from_str "1RB0RG_0LC1RF_1LG1RD_1LE0LD_1RB0LD_1RG---_0RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC1LF_1RG1LD_1RE0RD_1LB0RD_1LG---_0LA0RB") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3122_09 : ~halts (TM_from_str "1RB0RG_0RC---_1LD0RF_1LE0LC_1RA1RD_1LC0LD_1RA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC---_1RD0LF_1RE0RC_1LA1LD_1RC0RD_1LA1RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3122_10 : ~halts (TM_from_str "1RB0RG_0RC0RD_1LA---_1LE1RE_1LF0RA_1LG0LE_1RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0LD_1RA---_1RE1LE_1RF0LA_1RG0RE_1LA0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3122_11 : ~halts (TM_from_str "1RB0RG_0RC1LC_1RD1RE_1LB0LD_0RA1RF_0RB1LD_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1RC_1LD1LE_1RB0RD_0LA1LF_0LB1RD_0RF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3122_12 : ~halts (TM_from_str "1RB0RG_0RC1RE_1LD0RF_1LB---_1RA0LF_1LE0LE_1RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1LE_1RD0LF_1RB---_1LA0RF_1RE0RE_1LA1LD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3122_13 : ~halts (TM_from_str "1RB0RG_1LB1RC_1RD0RB_1LE0RA_1LF0LF_1RC0LE_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RB1LC_1LD0LB_1RE0LA_1RF0RF_1LC0RE_0RE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3122_14 : ~halts (TM_from_str "1RB0RG_1LB1RC_1RD0RB_1LE0RA_1LF0LF_1RC0LE_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RB1LC_1LD0LB_1RE0LA_1RF0RF_1LC0RE_0LD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3122_15 : ~halts (TM_from_str "1RB0RG_1LC0RA_0LD1LB_1LE0LC_0RF0LB_0RB1LA_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LA_0RD1RB_1RE0RC_0LF0RB_0LB1RA_---0LE") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3122_16 : ~halts (TM_from_str "1RB0RG_1LC0RE_---0LD_1RA0LF_1RA1RA_1LG0LC_0LE1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LE_---0RD_1LA0RF_1LA1LA_1RG0RC_0RE1RD") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3122_17 : ~halts (TM_from_str "1RB0RG_1LC0RE_1LD0LC_1LA1LG_0LG1RF_0LD---_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LE_1RD0RC_1RA1RG_0RG1LF_0RD---_1LA0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3122_18 : ~halts (TM_from_str "1RB0RG_1LC0RF_0RE0LD_1RC0LF_1RA0RD_0LA0LD_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LF_0LE0RD_1LC0RF_1LA0LD_0RA0RD_1RF---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3122_19 : ~halts (TM_from_str "1RB0RG_1LC0RF_1LD1LC_0LE0LB_0RA0RG_---0RA_1LB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LF_1RD1RC_0RE0RB_0LA0LG_---0LA_1RB1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3122_20 : ~halts (TM_from_str "1RB0RG_1LC0RF_1RA0LD_0LE0LG_0RC0RG_1LC---_1RC1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LF_1LA0RD_0RE0RG_0LC0LG_1RC---_1LC1RD") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3122_21 : ~halts (TM_from_str "1RB0RG_1LC0RF_1RE0RD_1LG1LC_---0LF_1RC1LD_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LF_1LE0LD_1RG1RC_---0RF_1LC1RD_1LA0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3122_22 : ~halts (TM_from_str "1RB0RG_1LC0RG_0LG0LD_0LE1LC_0LF0LG_0RC---_1RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LG_0RG0RD_0RE1RC_0RF0RG_0LC---_1LA0RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3122_23 : ~halts (TM_from_str "1RB0RG_1LC1LA_---0LD_1LE1LD_0RF1LB_1RA1RF_1LD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1RA_---0RD_1RE1RD_0LF1RB_1LA1LF_1RD1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3122_24 : ~halts (TM_from_str "1RB0RG_1LC1LC_0LD0LC_0RE0LB_1RF1RC_0RA1RD_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1RC_0RD0RC_0LE0RB_1LF1LC_0LA1LD_1RC---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
