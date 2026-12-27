(* CTL7D_5114.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5114) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5114_00 : ~halts (TM_from_str "1RB0RB_1RC0RA_0LD1LF_1LB1LE_0LF0RC_0LC1RG_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC0LA_0RD1RF_1RB1RE_0RF0LC_0RC1LG_---1LD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5114_01 : ~halts (TM_from_str "1RB0RB_1RC1LD_1LB0RA_0LG1RE_0LF0RD_0LD1LF_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC1RD_1RB0LA_0RG1LE_0RF0LD_0RD1RF_1LB---") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5114_02 : ~halts (TM_from_str "1RB0RB_1RC1LE_1LD0RA_0LF0RE_0LG1RD_0LE1LF_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC1RE_1RD0LA_0RF0LE_0RG1LD_0RE1RF_1LB---") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5114_03 : ~halts (TM_from_str "1RB0RB_1RC1RB_1LD1RE_1LF1LE_1LA0LD_1LE0LG_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC1LB_1RD1LE_1RF1RE_1RA0RD_1RE0RG_---0RB") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5114_04 : ~halts (TM_from_str "1RB0RB_1RC1RG_1LD1RB_1LG1LE_1LE0RF_---0LC_1RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC1LG_1RD1LB_1RG1RE_1RE0LF_---0RC_1LA0LE") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5114_05 : ~halts (TM_from_str "1RB0RC_0LA0RF_1LD1RB_1LE1LB_1LA0LD_0RG1RC_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RA0LF_1RD1LB_1RE1RB_1RA0RD_0LG1LC_---1LC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5114_06 : ~halts (TM_from_str "1RB0RC_0LC0RA_1RF1LD_0LE1LE_1RF1LB_0RG1LC_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC0LA_1LF1RD_0RE1RE_1LF1RB_0LG1RC_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5114_07 : ~halts (TM_from_str "1RB0RC_0RC0LG_1RD1RG_1LE1LE_1LF1LE_1LA0LD_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC0RG_1LD1LG_1RE1RE_1RF1RE_1RA0RD_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5114_08 : ~halts (TM_from_str "1RB0RC_0RC1LF_1RD0LB_0RE1RA_1LF---_1LB0LG_0LC1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC1RF_1LD0RB_0LE1LA_1RF---_1RB0RG_0RC1LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5114_09 : ~halts (TM_from_str "1RB0RC_1LA1RA_0RF0LD_1LE---_1LC0LE_1LG1LF_0RB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA1LA_0LF0RD_1RE---_1RC0RE_1RG1RF_0LB0RG") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5114_10 : ~halts (TM_from_str "1RB0RC_1LB0RA_1RD1RA_0LE0LG_1LF0LE_0LA1RD_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RB0LA_1LD1LA_0RE0RG_1RF0RE_0RA1LD_---1RD") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5114_11 : ~halts (TM_from_str "1RB0RC_1LC---_0LA1RD_1RA1LE_1LG1LF_1RA0LE_0RC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC---_0RA1LD_1LA1RE_1RG1RF_1LA0RE_0LC0LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5114_12 : ~halts (TM_from_str "1RB0RC_1LC0LC_1RD1LB_1RB0RE_0LF0RA_0LG---_1LG0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0RC_1LD1RB_1LB0LE_0RF0LA_0RG---_1RG0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5114_13 : ~halts (TM_from_str "1RB0RC_1LC0LF_1RD0LB_0RA1LE_0LD0LD_0LB1LG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0RF_1LD0RB_0LA1RE_0RD0RD_0RB1RG_0RC---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5114_14 : ~halts (TM_from_str "1RB0RC_1LC0LF_1RD0LB_0RA1LE_1RB0LD_0LB1LG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0RF_1LD0RB_0LA1RE_1LB0RD_0RB1RG_0RC---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5114_15 : ~halts (TM_from_str "1RB0RC_1LC0LF_1RD0LB_0RA1LE_1RD0LD_1RG1LG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0RF_1LD0RB_0LA1RE_1LD0RD_1LG1RG_0RC---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5114_16 : ~halts (TM_from_str "1RB0RC_1LC0RC_1RE0LD_1LB0LG_0LF0RA_0LB1LF_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LC_1LE0RD_1RB0RG_0RF0LA_0RB1RF_1RE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5114_17 : ~halts (TM_from_str "1RB0RC_1LC0RE_1LF1LD_1LA0RA_---1RD_1LG1RG_0LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LE_1RF1RD_1RA0LA_---1LD_1RG1LG_0RA0RF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5114_18 : ~halts (TM_from_str "1RB0RC_1LC1LA_1RD0LB_1RF1RE_0RA0RG_1LC1RF_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1RA_1LD0RB_1LF1LE_0LA0LG_1RC1LF_1LF---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5114_19 : ~halts (TM_from_str "1RB0RC_1LC1LE_1LA0LD_0LB1RB_1LG0RF_0RA1RF_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1RE_1RA0RD_0RB1LB_1RG0LF_0LA1LF_0RF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5114_20 : ~halts (TM_from_str "1RB0RC_1LC1LE_1RD1LB_1LB0RA_1LB0LF_0LA0LG_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1RE_1LD1RB_1RB0LA_1RB0RF_0RA0RG_---1RA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5114_21 : ~halts (TM_from_str "1RB0RC_1RC---_1LD0RD_1LE1RA_1LG0LF_0LE0RC_0RD1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC---_1RD0LD_1RE1LA_1RG0RF_0RE0LC_0LD1RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5114_22 : ~halts (TM_from_str "1RB0RC_1RC0RA_1LD0LF_1RE0LD_0LC0RG_1LD0LA_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC0LA_1RD0RF_1LE0RD_0RC0LG_1RD0RA_0LA---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5114_23 : ~halts (TM_from_str "1RB0RD_0LC1LA_1RD0LD_1RE1LB_1RF0RA_1LC0RG_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0RC1RA_1LD0RD_1LE1RB_1LF0LA_1RC0LG_---0LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5114_24 : ~halts (TM_from_str "1RB0RD_1LC1LC_1RF1LD_0RE0LB_1LC1LB_---1RG_0RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1RC_1LF1RD_0LE0RB_1RC1RB_---1LG_0LA1LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
