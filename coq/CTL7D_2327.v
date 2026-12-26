(* CTL7D_2327.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2327) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2327_00 : ~halts (TM_from_str "1RB0RD_1RC1RF_1LA1LE_0RA1RE_1LC0LC_1RG0RB_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1LF_1RA1RE_0LA1LE_1RC0RC_1LG0LB_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2327_01 : ~halts (TM_from_str "1RB0RE_0LC0RD_0RA1LD_1LC0LF_1LE1RA_1LD0LG_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC0LD_0LA1RD_1RC0RF_1RE1LA_1RD0RG_1RF---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2327_02 : ~halts (TM_from_str "1RB0RE_0LC0RF_1LD1RC_1RA0LB_0RA0LG_0RD0RG_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC0LF_1RD1LC_1LA0RB_0LA0RG_0LD0LG_0RB---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2327_03 : ~halts (TM_from_str "1RB0RE_0LC0RF_1LD1RC_1RA0LB_0RA0RG_0RD0LB_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC0LF_1RD1LC_1LA0RB_0LA0LG_0LD0RB_0RA---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2327_04 : ~halts (TM_from_str "1RB0RE_0LC0RF_1LD1RC_1RA0LB_0RA1RG_0RD0LC_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC0LF_1RD1LC_1LA0RB_0LA1LG_0LD0RC_0LB---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2327_05 : ~halts (TM_from_str "1RB0RE_0LC1RA_0RB1LD_1LA1LF_1LC0LG_0RC1LE_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC1LA_0LB1RD_1RA1RF_1RC0RG_0LC1RE_0RD---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2327_06 : ~halts (TM_from_str "1RB0RE_0RC0RA_0LD0RC_1LE0LF_1RA0LD_1LD0RG_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0LA_0RD0LC_1RE0RF_1LA0RD_1RD0LG_1LF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2327_07 : ~halts (TM_from_str "1RB0RE_0RC1LE_1LD0LD_1RA0LC_1RF0RC_0RG1RD_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC1RE_1RD0RD_1LA0RC_1LF0LC_0LG1LD_1RC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2327_08 : ~halts (TM_from_str "1RB0RE_0RC1LF_1LD1RC_1LA0LF_1LA1LD_1LG0LA_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC1RF_1RD1LC_1RA0RF_1RA1RD_1RG0RA_---1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2327_09 : ~halts (TM_from_str "1RB0RE_0RC1RC_1LD0RF_1RB0LE_1RD0LD_0LG0RG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC1LC_1RD0LF_1LB0RE_1LD0RD_0RG0LG_0RA---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2327_10 : ~halts (TM_from_str "1RB0RE_0RC1RG_1LC1RD_1RE1LE_1RF0LF_1RA0LE_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC1LG_1RC1LD_1LE1RE_1LF0RF_1LA0RE_---0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2327_11 : ~halts (TM_from_str "1RB0RE_1LC---_1RB1LD_1RA0LG_1RA1RF_1RC0LC_1LD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC---_1LB1RD_1LA0RG_1LA1LF_1LC0RC_1RD0RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2327_12 : ~halts (TM_from_str "1RB0RE_1LC0LA_1LD0LD_1RA0LC_1RF1RG_1RB1LE_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RA_1RD0RD_1LA0RC_1LF1LG_1LB1RE_---1LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2327_13 : ~halts (TM_from_str "1RB0RE_1LC0LA_1RF1LD_1RC1LE_0LD0LE_1LF1RG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RA_1LF1RD_1LC1RE_0RD0RE_1RF1LG_---0LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2327_14 : ~halts (TM_from_str "1RB0RE_1LC0LE_1LD1LD_1RA0LF_1RF1RA_1LG1LD_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RE_1RD1RD_1LA0RF_1LF1LA_1RG1RD_---1RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2327_15 : ~halts (TM_from_str "1RB0RE_1LC0LE_1RF1RD_---1LB_1LB1LC_0LF0RG_1RA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RE_1LF1LD_---1RB_1RB1RC_0RF0LG_1LA0LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2327_16 : ~halts (TM_from_str "1RB0RE_1LC0LF_1RD0LC_0LE---_1LF1RE_0RF1LG_1RA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RF_1LD0RC_0RE---_1RF1LE_0LF1RG_1LA1RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2327_17 : ~halts (TM_from_str "1RB0RE_1LC0RA_1LD0LB_1RB0LC_1RF---_1RG1RC_0RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LA_1RD0RB_1LB0RC_1LF---_1LG1LC_0LD0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2327_18 : ~halts (TM_from_str "1RB0RE_1LC0RA_1LE0LD_0LB1LF_1RA0LC_1RG---_1LE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LA_1RE0RD_0RB1RF_1LA0RC_1LG---_1RE1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2327_19 : ~halts (TM_from_str "1RB0RE_1LC0RF_1LD0LD_0RE0LC_1LB1RA_0RE1RG_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LF_1RD0RD_0LE0RC_1RB1LA_0LE1LG_---1LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2327_20 : ~halts (TM_from_str "1RB0RE_1LC0RF_1RD1LB_0LC0RE_0LD1RA_1RG1LD_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LF_1LD1RB_0RC0LE_0RD1LA_1LG1RD_---0LB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2327_21 : ~halts (TM_from_str "1RB0RE_1LC1LB_1RA0LD_0LB1RD_0RF0LE_1RA0RG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RB_1LA0RD_0RB1LD_0LF0RE_1LA0LG_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2327_22 : ~halts (TM_from_str "1RB0RE_1LC1LB_1RA0LD_0LB1RD_0RF1RA_1RA1RG_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RB_1LA0RD_0RB1LD_0LF1LA_1LA1LG_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2327_23 : ~halts (TM_from_str "1RB0RE_1LC1LB_1RA0LD_1LB0LF_1RA1LE_0LG1LC_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RB_1LA0RD_1RB0RF_1LA1RE_0RG1RC_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2327_24 : ~halts (TM_from_str "1RB0RE_1LC1LB_1RA1LD_0LB1LG_1LC1RF_0RA0LC_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RB_1LA1RD_0RB1RG_1RC1LF_0LA0RC_0LC---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
