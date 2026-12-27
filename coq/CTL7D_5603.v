(* CTL7D_5603.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5603) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5603_00 : ~halts (TM_from_str "1RB1LG_0LC0RA_0RF0LD_1LE---_0LB1LB_1RA1RG_1LC0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC0LA_0LF0RD_1RE---_0RB1RB_1LA1LG_1RC0LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5603_01 : ~halts (TM_from_str "1RB1LG_0RC1LC_1LD1LE_1LC0RD_0RF0LA_0RB1RF_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1RC_1RD1RE_1RC0LD_0LF0RA_0LB1LF_---1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5603_02 : ~halts (TM_from_str "1RB1LG_1LC0LB_0RF1RD_0RC0LE_1LA1LF_1LE1RC_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0RB_0LF1LD_0LC0RE_1RA1RF_1RE1LC_1LE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5603_03 : ~halts (TM_from_str "1RB1LG_1LC0RE_0RA1LD_0RB1LF_1RA0LE_0LA0LC_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LE_0LA1RD_0LB1RF_1LA0RE_0RA0RC_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5603_04 : ~halts (TM_from_str "1RB1LG_1LC1RD_0RB0LC_1RA0RE_1LF1RE_0LD0LG_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LD_0LB0RC_1LA0LE_1RF1LE_0RD0RG_---0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5603_05 : ~halts (TM_from_str "1RB1LG_1LC1RF_1LE0LD_0LE---_0RB0LG_0RA1RF_0RE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LF_1RE0RD_0RE---_0LB0RG_0LA1LF_0LE0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5603_06 : ~halts (TM_from_str "1RB1LG_1LC1RG_0LD0LC_1LE0RF_0RD0LA_0RB---_1RB1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LG_0RD0RC_1RE0LF_0LD0RA_0LB---_1LB1LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5603_07 : ~halts (TM_from_str "1RB1LG_1RC0RE_0RD1RF_1LE0RG_1RC---_1LA0LF_1RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0LE_0LD1LF_1RE0LG_1LC---_1RA0RF_1LA1LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5603_08 : ~halts (TM_from_str "1RB1LG_1RC0RF_1LD1RC_1RB1LE_1LA0LD_---0RB_1RE0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0LF_1RD1LC_1LB1RE_1RA0RD_---0LB_1LE0LG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5603_09 : ~halts (TM_from_str "1RB1LG_1RC1LA_0RD0RG_0RE---_1LE0LF_0LF1RB_0RB0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1RA_0LD0LG_0LE---_1RE0RF_0RF1LB_0LB0LC") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5603_10 : ~halts (TM_from_str "1RB1RA_0LC0LE_0RA1LD_1LC0LC_1RC0RF_1RG---_0RE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RC0RE_0LA1RD_1RC0RC_1LC0LF_1LG---_0LE0RB") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5603_11 : ~halts (TM_from_str "1RB1RA_0LC1RA_0LG0RD_1RE0RE_1LF0RB_1LD0LE_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RC1LA_0RG0LD_1LE0LE_1RF0LB_1RD0RE_---1RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5603_12 : ~halts (TM_from_str "1RB1RA_0RC0RE_1LD0RA_1LE---_1RC0LF_1LG1LE_0RB1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0LE_1RD0LA_1RE---_1LC0RF_1RG1RE_0LB1RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5603_13 : ~halts (TM_from_str "1RB1RA_0RC1LF_0LD0RA_1LE0LG_1LB0RB_0LC1RC_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC1RF_0RD0LA_1RE0RG_1RB0LB_0RC1LC_0LC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5603_14 : ~halts (TM_from_str "1RB1RA_0RC1RE_1LB0RD_0RE0RG_1LF---_0LF1LA_1LG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC1LE_1RB0LD_0LE0LG_1RF---_0RF1RA_1RG0LC") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5603_15 : ~halts (TM_from_str "1RB1RA_1LC0LD_---1LD_1LE1LF_1RE0RA_0LG0LB_0RD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0RD_---1RD_1RE1RF_1LE0LA_0RG0RB_0LD0LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5603_16 : ~halts (TM_from_str "1RB1RA_1LC0LE_0LF0LD_0RE0LC_1RA0RB_0RA0LG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0RE_0RF0RD_0LE0RC_1LA0LB_0LA0RG_---0LA") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5603_17 : ~halts (TM_from_str "1RB1RA_1LC0LF_1LD1LD_0RA1LE_1LB0RB_0LE1LG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0RF_1RD1RD_0LA1RE_1RB0LB_0RE1RG_---0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5603_18 : ~halts (TM_from_str "1RB1RA_1LC0RB_1LG1RD_1LD1LE_---1LF_0RA0LA_0LC0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LB_1RG1LD_1RD1RE_---1RF_0LA0RA_0RC0LB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5603_19 : ~halts (TM_from_str "1RB1RA_1LC1LE_0LF0LD_0RE0LC_1LF0LF_0RA1LG_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1RE_0RF0RD_0LE0RC_1RF0RF_0LA1RG_---0LE") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5603_20 : ~halts (TM_from_str "1RB1RA_1LC1LF_0LE0LD_0RB0LC_0RF0LG_1RB0RA_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1RF_0RE0RD_0LB0RC_0LF0RG_1LB0LA_---0LF") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5603_21 : ~halts (TM_from_str "1RB1RA_1LC1LF_1LD1LB_0LE0RA_0RA---_0RD0LG_1RE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1RF_1RD1RB_0RE0LA_0LA---_0LD0RG_1LE0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5603_22 : ~halts (TM_from_str "1RB1RA_1RC0LG_1RD1LC_0RE1LD_1RF0RA_0LG0LA_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0RG_1LD1RC_0LE1RD_1LF0LA_0RG0RA_---1RF") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5603_23 : ~halts (TM_from_str "1RB1RA_1RC1LG_1LD0LE_---1LE_1LF0LE_0RG1LD_0RA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC1RG_1RD0RE_---1RE_1RF0RE_0LG1RD_0LA0LB") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5603_24 : ~halts (TM_from_str "1RB1RB_1LC0LC_0RD1LB_0RE1RD_1LF1RF_1RA0RG_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC0RC_0LD1RB_0LE1LD_1RF1LF_1LA0LG_---1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
