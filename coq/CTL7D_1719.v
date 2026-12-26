(* CTL7D_1719.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1719) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1719_00 : ~halts (TM_from_str "1RB1LD_1RC1RE_1LA1RC_0LC0LA_0RB0RF_1RG0LF_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LE_1RA1LC_0RC0RA_0LB0LF_1LG0RF_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1719_01 : ~halts (TM_from_str "1RB1LD_1RC1RE_1RD---_1RE0LG_0LF0RA_1LA1RF_0LB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LE_1LD---_1LE0RG_0RF0LA_1RA1LF_0RB0RD") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1719_02 : ~halts (TM_from_str "1RB1LD_1RC1RF_1LA0RA_0LC0LE_0LD0RA_0RG1RD_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LF_1RA0LA_0RC0RE_0RD0LA_0LG1LD_0RB---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1719_03 : ~halts (TM_from_str "1RB1LD_1RC1RG_0LA1RA_---0RE_---1LF_1LG0RA_1LC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LG_0RA1LA_---0LE_---1RF_1RG0LA_1RC0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1719_04 : ~halts (TM_from_str "1RB1LD_1RC1RG_0RD0RB_1LE0LA_0LF1RF_1LA0LF_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LG_0LD0LB_1RE0RA_0RF1LF_1RA0RF_0LB---") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1719_05 : ~halts (TM_from_str "1RB1LD_1RC1RG_1LA0LF_---1RE_1RA0LC_1RG1LC_0RE0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LG_1RA0RF_---1LE_1LA0RC_1LG1RC_0LE0LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1719_06 : ~halts (TM_from_str "1RB1LE_0LB0RC_1RD0RA_1LA1LE_0LF1LG_1RE1LD_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RB0LC_1LD0LA_1RA1RE_0RF1RG_1LE1RD_0LB---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1719_07 : ~halts (TM_from_str "1RB1LE_0LC0LB_1RC1LD_0RA1RF_1LB1RG_---0RE_1LC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC0RB_1LC1RD_0LA1LF_1RB1LG_---0LE_1RC0LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1719_08 : ~halts (TM_from_str "1RB1LE_0LC0LG_0LF1RD_1LA0RC_1LB0RD_1RA---_0LE1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC0RG_0RF1LD_1RA0LC_1RB0LD_1LA---_0RE1RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1719_09 : ~halts (TM_from_str "1RB1LE_0LC0RA_1LE1RD_1RC0RG_0RG0LF_1LA0LC_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC0LA_1RE1LD_1LC0LG_0LG0RF_1RA0RC_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1719_10 : ~halts (TM_from_str "1RB1LE_0LC0RF_1RD1LD_1LC0RA_0LE1LC_1RG1RD_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC0LF_1LD1RD_1RC0LA_0RE1RC_1LG1LD_0LC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1719_11 : ~halts (TM_from_str "1RB1LE_0LC0RG_1RE1LD_1LC0LE_0LF0RA_---1LC_1RD1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC0LG_1LE1RD_1RC0RE_0RF0LA_---1RC_1LD1LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1719_12 : ~halts (TM_from_str "1RB1LE_0LC0RG_1RG1LD_1RA0LC_---0LF_1LC0LA_1LC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC0LG_1LG1RD_1LA0RC_---0RF_1RC0RA_1RC1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1719_13 : ~halts (TM_from_str "1RB1LE_0LC1LD_0LF1RD_1LA1RF_1LA0LA_1LG1RG_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC1RD_0RF1LD_1RA1LF_1RA0RA_1RG1LG_---0LC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1719_14 : ~halts (TM_from_str "1RB1LE_0LC1LD_1RG1LA_0RE0LD_0LF0LC_1LC1RF_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC1RD_1LG1RA_0LE0RD_0RF0RC_1RC1LF_---0LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1719_15 : ~halts (TM_from_str "1RB1LE_0LC1RD_---0RD_1LA0RE_0RF0LF_1LD0LG_1RE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC1LD_---0LD_1RA0LE_0LF0RF_1RD0RG_1LE0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1719_16 : ~halts (TM_from_str "1RB1LE_0RC---_1RD1LD_1LC0RE_1RG0LF_0LA1RB_0RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC---_1LD1RD_1RC0LE_1LG0RF_0RA1LB_0LA1LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1719_17 : ~halts (TM_from_str "1RB1LE_0RC0LA_1LD1RE_1RB1RG_1RF1LA_---0RD_1RA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0RA_1RD1LE_1LB1LG_1LF1RA_---0LD_1LA0LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1719_18 : ~halts (TM_from_str "1RB1LE_0RC0LC_1RD0RB_0RE0LE_1LF1LG_0LB0LA_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0RC_1LD0LB_0LE0RE_1RF1RG_0RB0RA_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1719_19 : ~halts (TM_from_str "1RB1LE_0RC0LF_1LD1RF_0LA---_0LC0LB_1RG0LB_1LB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0RF_1RD1LF_0RA---_0RC0RB_1LG0RB_1RB0LG") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1719_20 : ~halts (TM_from_str "1RB1LE_0RC0LG_1RD1RA_1RE---_1LF0LA_1RA1LG_1LA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0RG_1LD1LA_1LE---_1RF0RA_1LA1RG_1RA1RF") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1719_21 : ~halts (TM_from_str "1RB1LE_0RC0RE_0RD1RF_1LD0RA_1LF0LG_0LA0RB_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LE_0LD1LF_1RD0LA_1RF0RG_0RA0LB_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1719_22 : ~halts (TM_from_str "1RB1LE_0RC0RG_1LD0LF_1RA0LF_1LD0LD_1RD0LE_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LG_1RD0RF_1LA0RF_1RD0RD_1LD0RE_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1719_23 : ~halts (TM_from_str "1RB1LE_0RC1LB_1LD1RF_1LA1LD_0LD0LG_0RC1RF_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1RB_1RD1LF_1RA1RD_0RD0RG_0LC1LF_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1719_24 : ~halts (TM_from_str "1RB1LE_0RC1LC_0RD0LA_1LD0RE_1LG1RF_0LA0LB_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1RC_0LD0RA_1RD0LE_1RG1LF_0RA0RB_1RA---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
