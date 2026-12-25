(* CTL7D_720.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 720) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_720_00 : ~halts (TM_from_str "1RB---_1RC1LE_1RD1RF_0RE0RG_1LB0LB_1LB1RD_0LA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RE_1LD1LF_0LE0LG_1RB0RB_1RB1LD_0RA0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_720_01 : ~halts (TM_from_str "1RB---_1RC1RD_1LD1RA_1LE0LD_0LF0LE_1RG0LD_1RG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LD_1RD1LA_1RE0RD_0RF0RE_1LG0RD_1LG0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_720_02 : ~halts (TM_from_str "1RB---_1RC1RD_1LD1RG_1LE0LE_1RF0LD_0RC0RD_1LE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LD_1RD1LG_1RE0RE_1LF0RD_0LC0LD_1RE1LA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_720_03 : ~halts (TM_from_str "1RB---_1RC1RE_1LD1LB_1RF0LC_1RE0LD_0RC0RG_1RF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LE_1RD1RB_1LF0RC_1LE0RD_0LC0LG_1LF0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_720_04 : ~halts (TM_from_str "1RB---_1RC1RF_1LD0LD_0RE0LC_1LB1LF_1RG1RA_0RC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LF_1RD0RD_0LE0RC_1RB1RF_1LG1LA_0LC0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_720_05 : ~halts (TM_from_str "1RB---_1RC1RF_1RD0RC_0LE0LG_1LA0LE_1LF1LD_1RB1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LF_1LD0LC_0RE0RG_1RA0RE_1RF1RD_1LB1RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_720_06 : ~halts (TM_from_str "1RB---_1RC1RG_0RD0RB_1LE0LF_0LF0LG_0LG0LG_1RA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LG_0LD0LB_1RE0RF_0RF0RG_0RG0RG_1LA1RD") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_720_07 : ~halts (TM_from_str "1RB---_1RC1RG_1LD0RB_0LE1LD_1LF0LC_1LA1RE_1LE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LG_1RD0LB_0RE1RD_1RF0RC_1RA1LE_1RE1LG") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_720_08 : ~halts (TM_from_str "1RB---_1RC1RG_1LD0RC_0LG1LE_1LB1LF_0RF0LA_0RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LG_1RD0LC_0RG1RE_1RB1RF_0LF0RA_0LB0RD") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_720_09 : ~halts (TM_from_str "1RB---_1RC1RG_1LD1LC_1RB1LE_0LC1LF_0LA0LD_0RB1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LG_1RD1RC_1LB1RE_0RC1RF_0RA0RD_0LB1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_720_10 : ~halts (TM_from_str "1RB0LA_0LB0RC_1LD1RE_1LA1LB_1RF1RD_1RD1RG_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0RB0LC_1RD1LE_1RA1RB_1LF1LD_1LD1LG_---1LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 3)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_720_11 : ~halts (TM_from_str "1RB0LA_0RC0RD_0LC1LA_1RE0RG_1RF0RA_1LA0RA_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC0LD_0RC1RA_1LE0LG_1LF0LA_1RA0LA_1RC---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_720_12 : ~halts (TM_from_str "1RB0LA_0RC0RG_1LC1LD_0RA0LE_1RF1LE_0RD0LD_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC0LG_1RC1RD_0LA0RE_1LF1RE_0LD0RD_---1LA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_720_13 : ~halts (TM_from_str "1RB0LA_0RC0RG_1RD1RC_1RE0LF_1LE0RF_1LA1LF_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC0LG_1LD1LC_1LE0RF_1RE0LF_1RA1RF_---1LE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_720_14 : ~halts (TM_from_str "1RB0LA_0RC1LA_0LD---_1RE1LD_1RF0RD_1LG1RB_1LD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1RA_0RD---_1LE1RD_1LF0LD_1RG1LB_1RD0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_720_15 : ~halts (TM_from_str "1RB0LA_0RC1RC_1LD0RA_0LE1LA_0LA1LF_1LG---_1RB1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1LC_1RD0LA_0RE1RA_0RA1RF_1RG---_1LB1RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_720_16 : ~halts (TM_from_str "1RB0LA_1LB0LC_1RD0RE_1LE1RG_1LF1RC_0LA1LC_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RB0RC_1LD0LE_1RE1LG_1RF1LC_0RA1RC_---1LE") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_720_17 : ~halts (TM_from_str "1RB0LA_1LB0RC_---1RD_1LE0RA_0LF1LD_0LG0RD_1RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RB0LC_---1LD_1RE0LA_0RF1RD_0RG0LD_1LA0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_720_18 : ~halts (TM_from_str "1RB0LA_1LB1RC_---0RD_1LE0RF_1LE1LA_0LE1RG_0RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RB1LC_---0LD_1RE0LF_1RE1RA_0RE1LG_0LA1LF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_720_19 : ~halts (TM_from_str "1RB0LA_1LC0LB_1RD0LC_1LB0RE_1LC1RF_1RG1LA_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RB_1LD0RC_1RB0LE_1RC1LF_1LG1RA_1LE---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_720_20 : ~halts (TM_from_str "1RB0LA_1LC1RD_1RE1LA_1LB0RC_1RF1RG_1RA1LC_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1LD_1LE1RA_1RB0LC_1LF1LG_1LA1RC_---0LC") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_720_21 : ~halts (TM_from_str "1RB0LA_1RC0LF_1RD0RB_1RE0RF_1LD---_1RA1LG_1LF1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0RF_1LD0LB_1LE0LF_1RD---_1LA1RG_1RF1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_720_22 : ~halts (TM_from_str "1RB0LA_1RC0RA_1LD0RG_---0LE_1RF1LE_1LC1LD_0RD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LA_1RD0LG_---0RE_1LF1RE_1RC1RD_0LD1RA") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_720_23 : ~halts (TM_from_str "1RB0LA_1RC0RE_0RD1RA_1LE0RG_0LF1RC_1LE1LA_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LE_0LD1LA_1RE0LG_0RF1LC_1RE1RA_0LA---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_720_24 : ~halts (TM_from_str "1RB0LA_1RC0RG_1RD0RA_1LE0RA_0LF0LE_1LA1LE_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LG_1LD0LA_1RE0LA_0RF0RE_1RA1RE_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
