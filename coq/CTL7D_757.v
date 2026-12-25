(* CTL7D_757.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 757) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_757_00 : ~halts (TM_from_str "1RB0RG_0LC1RA_---1LD_0LE0LF_1RA0LA_0RC1LF_1RB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC1LA_---1RD_0RE0RF_1LA0RA_0LC1RF_1LB0LE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_757_01 : ~halts (TM_from_str "1RB0RG_0LC1RA_1LF0RD_1RE1RC_1RC1LC_0RB0LF_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC1LA_1RF0LD_1LE1LC_1LC1RC_0LB0RF_0LB---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_757_02 : ~halts (TM_from_str "1RB0RG_0LC1RC_0LD1LC_1RE0LE_1RF1LG_1LB1LA_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC1LC_0RD1RC_1LE0RE_1LF1RG_1RB1RA_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_757_03 : ~halts (TM_from_str "1RB0RG_0LC1RC_1RD0RB_1LE1RA_1LA1LF_1LE0LE_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC1LC_1LD0LB_1RE1LA_1RA1RF_1RE0RE_---1LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_757_04 : ~halts (TM_from_str "1RB0RG_0LC1RD_1LE1LA_0RC1RA_0LF---_0RF0RC_0RA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC1LD_1RE1RA_0LC1LA_0RF---_0LF0LC_0LA1RB") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_757_05 : ~halts (TM_from_str "1RB0RG_0LC1RD_1RA1LD_0RB0LE_1LD1LF_0LD1RA_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC1LD_1LA1RD_0LB0RE_1RD1RF_0RD1LA_1LE---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_757_06 : ~halts (TM_from_str "1RB0RG_0LC1RE_1LA1LD_1LC0LC_1RF0RB_0RD1RA_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC1LE_1RA1RD_1RC0RC_1LF0LB_0LD1LA_---1LD") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_757_07 : ~halts (TM_from_str "1RB0RG_0LC1RE_1LF1LD_1LA0LC_1RA0LC_0LE0RD_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC1LE_1RF1RD_1RA0RC_1LA0RC_0RE0LD_0LA---") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_757_08 : ~halts (TM_from_str "1RB0RG_0LC1RE_1LF1LD_1LA0LC_1RA0LC_0LE0RE_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC1LE_1RF1RD_1RA0RC_1LA0RC_0RE0LE_0LA---") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_757_09 : ~halts (TM_from_str "1RB0RG_0LC1RE_1RF1LD_1RE0LC_1RA0LD_1LE---_1RE1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC1LE_1LF1RD_1LE0RC_1LA0RD_1RE---_1LE1LF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_757_10 : ~halts (TM_from_str "1RB0RG_0LC1RF_---1RD_1LE0LE_1LF1LD_1RG0RC_0LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC1LF_---1LD_1RE0RE_1RF1RD_1LG0LC_0RG1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_757_11 : ~halts (TM_from_str "1RB0RG_0LC1RF_---1RD_1LE0LE_1LF1LD_1RG0RC_1LA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC1LF_---1LD_1RE0RE_1RF1RD_1LG0LC_1RA1LA") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_757_12 : ~halts (TM_from_str "1RB0RG_0LC1RF_0LD0RC_1RE0LE_0RF1LD_1LC1RA_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC1LF_0RD0LC_1LE0RE_0LF1RD_1RC1LA_0RC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_757_13 : ~halts (TM_from_str "1RB0RG_0LC1RF_0RA1LD_1LE0LD_0LC0RC_1RC1RB_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC1LF_0LA1RD_1RE0RD_0RC0LC_1LC1LB_0LD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_757_14 : ~halts (TM_from_str "1RB0RG_0LC1RF_0RA1LD_1LE0LD_0LC1LE_1RC1RB_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC1LF_0LA1RD_1RE0RD_0RC1RE_1LC1LB_0LD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_757_15 : ~halts (TM_from_str "1RB0RG_0LC1RF_1LD0LC_1RE0LF_1RA0RD_1LC0LB_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC1LF_1RD0RC_1LE0RF_1LA0LD_1RC0RB_0LB---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_757_16 : ~halts (TM_from_str "1RB0RG_0RC---_0RD0LA_1LC1RE_0LF0RF_1RA1LG_0LE1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC---_0LD0RA_1RC1LE_0RF0LF_1LA1RG_0RE1RF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_757_17 : ~halts (TM_from_str "1RB0RG_0RC---_0RD0LA_1RE---_0LF0RF_1RA1LG_0LE1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC---_0LD0RA_1LE---_0RF0LF_1LA1RG_0RE1RF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_757_18 : ~halts (TM_from_str "1RB0RG_0RC---_0RD1LC_1RE0LA_0LF0RF_1RA1LG_0LE1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC---_0LD1RC_1LE0RA_0RF0LF_1LA1RG_0RE1RF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_757_19 : ~halts (TM_from_str "1RB0RG_0RC---_0RD1LG_1LE1LB_0LF0LC_1RB0LE_1RC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC---_0LD1RG_1RE1RB_0RF0RC_1LB0RE_1LC1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_757_20 : ~halts (TM_from_str "1RB0RG_0RC---_1LD0RF_1LE0LC_1RA1RD_1LC0LD_1RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC---_1RD0LF_1RE0RC_1LA1LD_1RC0RD_1LA0LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_757_21 : ~halts (TM_from_str "1RB0RG_0RC---_1LD0RG_0LE1RA_1RD0LF_1LE0LA_0LA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC---_1RD0LG_0RE1LA_1LD0RF_1RE0RA_0RA1LD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_757_22 : ~halts (TM_from_str "1RB0RG_0RC---_1LD0RG_0LE1RA_1RD0LF_1LE0RC_0LA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC---_1RD0LG_0RE1LA_1LD0RF_1RE0LC_0RA1LD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_757_23 : ~halts (TM_from_str "1RB0RG_0RC---_1LD0RG_1LE0LC_0LF1LD_1LB1RC_1RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC---_1RD0LG_1RE0RC_0RF1RD_1RB1LC_1LA1LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_757_24 : ~halts (TM_from_str "1RB0RG_0RC---_1LD0RG_1LE0LC_1LF1LD_1RF1RE_1RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC---_1RD0LG_1RE0RC_1RF1RD_1LF1LE_1LA1LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
