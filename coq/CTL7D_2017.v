(* CTL7D_2017.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2017) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2017_00 : ~halts (TM_from_str "1RB1LG_1RC1RE_0LD1LF_---1RE_1LC1RA_1LA0LB_0LC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1LE_0RD1RF_---1LE_1RC1LA_1RA0RB_0RC0LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2017_01 : ~halts (TM_from_str "1RB1RA_0LB0RC_1RD0LG_1LE0RA_1LF0LD_0RA0LG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RB0LC_1LD0RG_1RE0LA_1RF0RD_0LA0RG_0RE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2017_02 : ~halts (TM_from_str "1RB1RA_0RC0RG_1LD1RB_1LE0LF_0RA0RD_1LD0LF_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0LG_1RD1LB_1RE0RF_0LA0LD_1RD0RF_0LF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2017_03 : ~halts (TM_from_str "1RB1RA_0RC0RG_1RD0LF_0RE1RA_1LF---_1LC0LC_0LD0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0LG_1LD0RF_0LE1LA_1RF---_1RC0RC_0RD0LG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2017_04 : ~halts (TM_from_str "1RB1RA_1LC0LC_1RD1LB_0RG1RE_---0RF_0RC1RF_1LA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0RC_1LD1RB_0LG1LE_---0LF_0LC1LF_1RA1LG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2017_05 : ~halts (TM_from_str "1RB1RA_1LC0LE_0LF0LD_1RE1LC_1RA0LG_0RE0LB_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0RE_0RF0RD_1LE1RC_1LA0RG_0LE0RB_---0LC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2017_06 : ~halts (TM_from_str "1RB1RA_1LC0RA_1LG0LD_1RE1LF_1LB0RD_0LC1LD_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LA_1RG0RD_1LE1RF_1RB0LD_0RC1RD_0LE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2017_07 : ~halts (TM_from_str "1RB1RA_1LC0RA_1RF0LD_1LE1LG_0LC0LE_1LA1RF_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LA_1LF0RD_1RE1RG_0RC0RE_1RA1LF_---1RB") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2017_08 : ~halts (TM_from_str "1RB1RA_1LC0RC_1LD0RB_1LE1LG_1LF0LB_1LA0LF_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LC_1RD0LB_1RE1RG_1RF0RB_1RA0RF_---0LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2017_09 : ~halts (TM_from_str "1RB1RA_1LC0RC_1LF1RD_1RA1LE_1LG0LB_1LD---_1RD0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LC_1RF1LD_1LA1RE_1RG0RB_1RD---_1LD0LG") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2017_10 : ~halts (TM_from_str "1RB1RA_1LC0RD_1LF1LD_0LE0RG_0RC---_1LG1RG_1RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LD_1RF1RD_0RE0LG_0LC---_1RG1LG_1LA0RB") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2017_11 : ~halts (TM_from_str "1RB1RA_1LC0RD_1RF0LD_0RE0LC_0LB0LB_1RA0RG_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LD_1LF0RD_0LE0RC_0RB0RB_1LA0LG_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2017_12 : ~halts (TM_from_str "1RB1RA_1LC0RE_0RF0LD_1LA0LC_1RF1RG_0LE0LA_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LE_0LF0RD_1RA0RC_1LF1LG_0RE0RA_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2017_13 : ~halts (TM_from_str "1RB1RA_1LC0RE_0RF0LD_1RA0LC_0RF1RG_1LG0LG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LE_0LF0RD_1LA0RC_0LF1LG_1RG0RG_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2017_14 : ~halts (TM_from_str "1RB1RA_1LC0RE_1LA1LD_0LE0LG_1RF0RD_0RB---_0LC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LE_1RA1RD_0RE0RG_1LF0LD_0LB---_0RC0RD") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2017_15 : ~halts (TM_from_str "1RB1RA_1LC0RE_1RD0LD_1RA0LC_0RF0RG_1LD0RB_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LE_1LD0RD_1LA0RC_0LF0LG_1RD0LB_1RD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2017_16 : ~halts (TM_from_str "1RB1RA_1LC0RF_---0LD_1RE1LG_0LA0LC_1RA1LE_1RG1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LF_---0RD_1LE1RG_0RA0RC_1LA1RE_1LG1RF") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2017_17 : ~halts (TM_from_str "1RB1RA_1LC0RF_1LG1LD_1RE0LC_---1RB_0LA0RD_1LA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LF_1RG1RD_1LE0RC_---1LB_0RA0LD_1RA0LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2017_18 : ~halts (TM_from_str "1RB1RA_1LC1LG_1LD0LC_1RE0LC_1LA1RF_0RD1LA_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1RG_1RD0RC_1LE0RC_1RA1LF_0LD1RA_---1RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2017_19 : ~halts (TM_from_str "1RB1RA_1LC1RD_1LF1LD_1LE0LC_1RA0RA_0RG0LG_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LD_1RF1RD_1RE0RC_1LA0LA_0LG0RG_---0RA") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2017_20 : ~halts (TM_from_str "1RB1RA_1LC1RF_---0LD_1LE1LG_1LF0LC_0RA0LC_0LE0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LF_---0RD_1RE1RG_1RF0RC_0LA0RC_0RE0LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2017_21 : ~halts (TM_from_str "1RB1RA_1LC1RF_1RE0LD_1LC0LC_1RA0RC_0RG---_1RE0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LF_1LE0RD_1RC0RC_1LA0LC_0LG---_1LE0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2017_22 : ~halts (TM_from_str "1RB1RA_1RC---_1RD1LE_1RE0RG_1LF1RG_1LC0LF_1RA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC---_1LD1RE_1LE0LG_1RF1LG_1RC0RF_1LA1RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2017_23 : ~halts (TM_from_str "1RB1RA_1RC0LD_0RD---_1RE1RG_1LF1LE_0RD0LF_0LE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0RD_0LD---_1LE1LG_1RF1RE_0LD0RF_0RE0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2017_24 : ~halts (TM_from_str "1RB1RA_1RC0LE_0RD0LC_1RE0RF_1LC1LE_1RG1LF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0RE_0LD0RC_1LE0LF_1RC1RE_1LG1RF_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
