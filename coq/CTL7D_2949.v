(* CTL7D_2949.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2949) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2949_00 : ~halts (TM_from_str "1RB1RF_1RC0RD_1LD0LG_1LF1LE_0RC0LD_0RA1RE_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0LD_1RD0RG_1RF1RE_0LC0RD_0LA1LE_1RA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2949_01 : ~halts (TM_from_str "1RB1RF_1RC1RB_1LD1LG_1RA0LE_1LD0LE_0RD1LB_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1LB_1RD1RG_1LA0RE_1RD0RE_0LD1RB_---1RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2949_02 : ~halts (TM_from_str "1RB1RG_0LC---_---1LD_1LE0LD_1RF0LF_1RA1LF_1RF0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC---_---1RD_1RE0RD_1LF0RF_1LA1RF_1LF0LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2949_03 : ~halts (TM_from_str "1RB1RG_0LC---_0RD0RB_1LE1RA_1LF0LF_1RA0LE_1LG0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC---_0LD0LB_1RE1LA_1RF0RF_1LA0RE_1RG0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2949_04 : ~halts (TM_from_str "1RB1RG_0LC0LD_1RE0LD_0RC1LB_1RF1RD_1LC1RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC0RD_1LE0RD_0LC1RB_1LF1LD_1RC1LG_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2949_05 : ~halts (TM_from_str "1RB1RG_0RC---_1LD1RD_0LE0LC_1RE0RF_1LC1RA_1LE0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC---_1RD1LD_0RE0RC_1LE0LF_1RC1LA_1RE0LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2949_06 : ~halts (TM_from_str "1RB1RG_0RC0LE_1RD0RA_1LB0LF_0LD---_1LD1RG_0RF0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0RE_1LD0LA_1RB0RF_0RD---_1RD1LG_0LF0LD") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2949_07 : ~halts (TM_from_str "1RB1RG_0RC0LF_1LD0LD_1RE0LC_0RA1RC_1LB0RF_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0RF_1RD0RD_1LE0RC_0LA1LC_1RB0LF_1LF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2949_08 : ~halts (TM_from_str "1RB1RG_0RC0LF_1RD1RA_1LE0LB_0LA0LD_0RE0RF_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0RF_1LD1LA_1RE0RB_0RA0RD_0LE0LF_0RB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2949_09 : ~halts (TM_from_str "1RB1RG_0RC0LG_0LD1RB_1LE0RB_0LA1LF_1LB---_1LG1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0RG_0RD1LB_1RE0LB_0RA1RF_1RB---_1RG1RC") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2949_10 : ~halts (TM_from_str "1RB1RG_1LB0LC_1RD0LA_1RE1LA_1LC1RF_0RG---_0LD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RB0RC_1LD0RA_1LE1RA_1RC1LF_0LG---_0RD0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2949_11 : ~halts (TM_from_str "1RB1RG_1LC---_1RE1LD_1LC0LC_1RC0LF_0RA1RF_0RE1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC---_1LE1RD_1RC0RC_1LC0RF_0LA1LF_0LE1LF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2949_12 : ~halts (TM_from_str "1RB1RG_1LC0LA_1LA1RD_0RC1LE_---0LF_1RC0LD_1LB0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RA_1RA1LD_0LC1RE_---0RF_1LC0RD_1RB0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2949_13 : ~halts (TM_from_str "1RB1RG_1LC0LF_0RA0LD_0LE0LD_1RC0LB_0LD0RG_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RF_0LA0RD_0RE0RD_1LC0RB_0RD0LG_1LE---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2949_14 : ~halts (TM_from_str "1RB1RG_1LC0RA_0LG1LD_0LE---_0LF1RG_0LB1LD_1LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LA_0RG1RD_0RE---_0RF1LG_0RB1RD_1RA0RB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2949_15 : ~halts (TM_from_str "1RB1RG_1LC0RA_1LA0LD_1LE---_1LF0LB_1LC1LG_1LF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LA_1RA0RD_1RE---_1RF0RB_1RC1RG_1RF0RB") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2949_16 : ~halts (TM_from_str "1RB1RG_1LC0RA_1RB0RD_1RF1LE_0LD0LE_1RC0LE_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LA_1LB0LD_1LF1RE_0RD0RE_1LC0RE_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2949_17 : ~halts (TM_from_str "1RB1RG_1LC0RE_1RD0LD_1RA0LC_1RF1RD_0LE1RB_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LE_1LD0RD_1LA0RC_1LF1LD_0RE1LB_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2949_18 : ~halts (TM_from_str "1RB1RG_1LC0RE_1RF1LD_0LE0RC_1RA1RC_1RA0LF_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LE_1LF1RD_0RE0LC_1LA1LC_1LA0RF_0RB---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2949_19 : ~halts (TM_from_str "1RB1RG_1LC0RF_0RA0LD_0LE1LD_1LA1LC_1RE---_1RC0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LF_0LA0RD_0RE1RD_1RA1RC_1LE---_1LC0LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2949_20 : ~halts (TM_from_str "1RB1RG_1LC0RF_1RE0LD_1LC0LC_1RA0RC_1LE---_1RE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LF_1LE0RD_1RC0RC_1LA0LC_1RE---_1LE0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2949_21 : ~halts (TM_from_str "1RB1RG_1LC0RG_0LD0RD_0LF0LE_0LF1LC_1LG0RB_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LG_0RD0LD_0RF0RE_0RF1RC_1RG0LB_1LA---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2949_22 : ~halts (TM_from_str "1RB1RG_1LC0RG_1LE0RD_0RF1LC_0LF1RD_1RA0LE_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LG_1RE0LD_0LF1RC_0RF1LD_1LA0RE_---0LE") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2949_23 : ~halts (TM_from_str "1RB1RG_1LC1LB_1RD0LB_0RA1RE_0RF1RG_---0RG_0LG1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RB_1LD0RB_0LA1LE_0LF1LG_---0LG_0RG1LD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2949_24 : ~halts (TM_from_str "1RB1RG_1LC1RF_0LA1RD_---1LE_0RB1LA_1RC0RE_1LB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LF_0RA1LD_---1RE_0LB1RA_1LC0LE_1RB0RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
