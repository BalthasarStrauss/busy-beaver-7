(* CTL7D_3714.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3714) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3714_00 : ~halts (TM_from_str "1RB1LC_1LA0RE_1RD0LA_1RG1RB_1RF0RA_0RC0LC_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LE_1LD0RA_1LG1LB_1LF0LA_0LC0RC_0RC---") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3714_01 : ~halts (TM_from_str "1RB1LC_1LA0RG_0RD---_0LE1LE_1LF0LD_1LA0LE_1RE0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LG_0LD---_0RE1RE_1RF0RD_1RA0RE_1LE0LB") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3714_02 : ~halts (TM_from_str "1RB1LC_1LA1LA_1RD1LF_1RA1RE_1RG0RC_1RD0LA_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RA_1LD1RF_1LA1LE_1LG0LC_1LD0RA_---1RB") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3714_03 : ~halts (TM_from_str "1RB1LC_1LA1RB_1RD0LF_0LA0RE_1LA1RD_1RB1LG_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LB_1LD0RF_0RA0LE_1RA1LD_1LB1RG_---0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3714_04 : ~halts (TM_from_str "1RB1LC_1LA1RB_1RD0LF_0LA0RE_1LA1RD_1RE1LG_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LB_1LD0RF_0RA0LE_1RA1LD_1LE1RG_---0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3714_05 : ~halts (TM_from_str "1RB1LC_1LC0LA_1RF0LD_1RE0LB_0RC1RG_1LD1RE_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0RA_1LF0RD_1LE0RB_0LC1LG_1RD1LE_1LC---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3714_06 : ~halts (TM_from_str "1RB1LC_1LC0RE_1LA1LD_0LC1LA_1RF1RB_---0RG_0LC1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LE_1RA1RD_0RC1RA_1LF1LB_---0LG_0RC1RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3714_07 : ~halts (TM_from_str "1RB1LC_1LC1LB_0RD0LC_1LE1RF_1LA0RB_---1RG_1LF0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1RB_0LD0RC_1RE1LF_1RA0LB_---1LG_1RF0LE") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3714_08 : ~halts (TM_from_str "1RB1LC_1LC1LB_1LD1LA_1RE0LB_---0RF_1LF0RG_1RE1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1RB_1RD1RA_1LE0RB_---0LF_1RF0LG_1LE1LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3714_09 : ~halts (TM_from_str "1RB1LC_1LC1RG_1RF1RD_0LF0RE_1LD1RD_0RA0LE_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1LG_1LF1LD_0RF0LE_1RD1LD_0LA0RE_0LF---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3714_10 : ~halts (TM_from_str "1RB1LC_1RC0LA_1LD0LF_0LE1LA_0RB---_0LA1RG_1LG0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0RA_1RD0RF_0RE1RA_0LB---_0RA1LG_1RG0LF") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3714_11 : ~halts (TM_from_str "1RB1LC_1RC0LE_1LC0LD_1LG1LE_1LF0RA_0LB---_0RG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0RE_1RC0RD_1RG1RE_1RF0LA_0RB---_0LG1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3714_12 : ~halts (TM_from_str "1RB1LC_1RC0RB_1LD1RD_1RE0LD_0RF0RG_1LA1RF_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0LB_1RD1LD_1LE0RD_0LF0LG_1RA1LF_---0LF") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3714_13 : ~halts (TM_from_str "1RB1LC_1RC0RE_1RD0LC_1LA0RA_1RG0RF_0LB1RD_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0LE_1LD0RC_1RA0LA_1LG0LF_0RB1LD_0LD---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3714_14 : ~halts (TM_from_str "1RB1LC_1RC0RF_1LA0LD_0LE0LC_1RA0LG_0RA1RB_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0LF_1RA0RD_0RE0RC_1LA0RG_0LA1LB_1LA---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3714_15 : ~halts (TM_from_str "1RB1LC_1RC0RF_1LD0LF_0RF1LE_0LG1LC_0LA1RB_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0LF_1RD0RF_0LF1RE_0RG1RC_0RA1LB_---1LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3714_16 : ~halts (TM_from_str "1RB1LC_1RC1LB_1LD0RB_1LE0RA_0LF0RG_1LB0LG_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1RB_1RD0LB_1RE0LA_0RF0LG_1RB0RG_---1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3714_17 : ~halts (TM_from_str "1RB1LD_0LC0RF_0RD1RC_1LE1LA_1RF1LE_0RG0LD_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC0LF_0LD1LC_1RE1RA_1LF1RE_0LG0RD_---1LC") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3714_18 : ~halts (TM_from_str "1RB1LD_0RC---_1LD0RC_1LE0RF_1LF0LE_1RA1RG_0RC1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC---_1RD0LC_1RE0LF_1RF0RE_1LA1LG_0LC1LD") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3714_19 : ~halts (TM_from_str "1RB1LD_0RC0RB_1LD0LE_0LA---_1LE1LF_0LG---_0RA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0LB_1RD0RE_0RA---_1RE1RF_0RG---_0LA0LC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3714_20 : ~halts (TM_from_str "1RB1LD_0RC0RB_1LD1RB_0LE0LG_1LF0LF_1LA0LD_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0LB_1RD1LB_0RE0RG_1RF0RF_1RA0RD_1RA---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3714_21 : ~halts (TM_from_str "1RB1LD_0RC1LC_1RD0LA_1RE1LA_1LA0RF_0RC0RG_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1RC_1LD0RA_1LE1RA_1RA0LF_0LC0LG_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3714_22 : ~halts (TM_from_str "1RB1LD_0RC1RB_1LD1RD_1LE1LG_0LA1LF_0RA0LE_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LB_1RD1LD_1RE1RG_0RA1RF_0LA0RE_---0LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3714_23 : ~halts (TM_from_str "1RB1LD_0RC1RE_1LC1RD_1LA0LA_---0RF_1RG0RC_0LD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LE_1RC1LD_1RA0RA_---0LF_1LG0LC_0RD1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3714_24 : ~halts (TM_from_str "1RB1LD_1LC0LC_1RD0LB_0RG1RE_1LA0RF_1LB1RD_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0RC_1LD0RB_0LG1LE_1RA0LF_1RB1LD_1RB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
