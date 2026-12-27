(* CTL7D_3623.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3623) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3623_00 : ~halts (TM_from_str "1RB0RC_0RC---_1RD1LE_1LC1RF_1LC0RF_0RA0LG_0LC0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC---_1LD1RE_1RC1LF_1RC0LF_0LA0RG_0RC0LC") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3623_01 : ~halts (TM_from_str "1RB0RC_0RC0LA_1RD0LD_0LE0RG_---1LF_0LG0LC_1RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC0RA_1LD0RD_0RE0LG_---1RF_0RG0RC_1LA1RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3623_02 : ~halts (TM_from_str "1RB0RC_0RC0LB_1LD0RF_1LE1LG_1LF0LD_1RA0LC_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC0RB_1RD0LF_1RE1RG_1RF0RD_1LA0RC_1RE---") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3623_03 : ~halts (TM_from_str "1RB0RC_0RC0LE_1LD0RG_1LE---_1LG0LF_1LE1LF_1RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC0RE_1RD0LG_1RE---_1RG0RF_1RE1RF_1LA0RC") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3623_04 : ~halts (TM_from_str "1RB0RC_0RC1LC_1LD1RA_1LE0LG_1RF0LB_---0RC_1LF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC1RC_1RD1LA_1RE0RG_1LF0RB_---0LC_1RF0RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3623_05 : ~halts (TM_from_str "1RB0RC_0RC1RA_0RD0RE_0LE0RG_1LF0LC_0LG---_1LA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC1LA_0LD0LE_0RE0LG_1RF0RC_0RG---_1RA1LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3623_06 : ~halts (TM_from_str "1RB0RC_0RC1RE_1RD0LF_1RE0RD_1LE1LA_1LF1LG_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC1LE_1LD0RF_1LE0LD_1RE1RA_1RF1RG_0RB---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3623_07 : ~halts (TM_from_str "1RB0RC_0RC1RF_1LD1RA_1LE0LE_1LB1LD_1RG1LD_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC1LF_1RD1LA_1RE0RE_1RB1RD_1LG1RD_---1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3623_08 : ~halts (TM_from_str "1RB0RC_0RC1RF_1LD1RA_1LE1LC_0RC0LD_0RG1RD_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC1LF_1RD1LA_1RE1RC_0LC0RD_0LG1LD_---1LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3623_09 : ~halts (TM_from_str "1RB0RC_1LA---_0LD1LC_1RE0LE_0RF1LA_1LG1RE_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA---_0RD1RC_1LE0RE_0LF1RA_1RG1LE_1LC---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3623_10 : ~halts (TM_from_str "1RB0RC_1LA0RD_1LE1LB_---0RE_0LF1LE_1RG0LG_1RC1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA0LD_1RE1RB_---0LE_0RF1RE_1LG0RG_1LC1RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3623_11 : ~halts (TM_from_str "1RB0RC_1LA1RE_1LD1LC_1LA0LC_---1RF_0LG0RG_0LG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA1LE_1RD1RC_1RA0RC_---1LF_0RG0LG_0RG0LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3623_12 : ~halts (TM_from_str "1RB0RC_1LC0LD_1RA0LB_1LB0RE_0RF---_1RG1RD_1LA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0RD_1LA0RB_1RB0LE_0LF---_1LG1LD_1RA1LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3623_13 : ~halts (TM_from_str "1RB0RC_1LC0LE_1RA1LD_0LC0LF_1LG1RC_1LA0LB_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0RE_1LA1RD_0RC0RF_1RG1LC_1RA0RB_---0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3623_14 : ~halts (TM_from_str "1RB0RC_1LC0RA_0LF1LD_1LE0LA_1RD0LB_1LA0LG_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LA_0RF1RD_1RE0RA_1LD0RB_1RA0RG_0LB---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3623_15 : ~halts (TM_from_str "1RB0RC_1LC0RA_0RE0LD_1LE0LG_1LF0LE_1RB0LB_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LA_0LE0RD_1RE0RG_1RF0RE_1LB0RB_0LB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3623_16 : ~halts (TM_from_str "1RB0RC_1LC0RB_0RE0LD_0LC1LG_1LF1RA_1LA0LB_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LB_0LE0RD_0RC1RG_1RF1LA_1RA0RB_1RE---") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3623_17 : ~halts (TM_from_str "1RB0RC_1LC0RD_1RE0LD_0LC1RG_1RF---_0RA1RG_1LD0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LD_1LE0RD_0RC1LG_1LF---_0LA1LG_1RD0LG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3623_18 : ~halts (TM_from_str "1RB0RC_1LC0RE_0LD0LB_1LA0LD_1RF0RG_0LF0RA_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LE_0RD0RB_1RA0RD_1LF0LG_0RF0LA_1RB---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3623_19 : ~halts (TM_from_str "1RB0RC_1LC0RE_1LD0LD_1RA0LF_0LD1RD_0LG0LC_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LE_1RD0RD_1LA0RF_0RD1LD_0RG0RC_0RB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3623_20 : ~halts (TM_from_str "1RB0RC_1LC1LA_1RF0LD_1RA1LE_0LG0LA_---1LD_1RG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1RA_1LF0RD_1LA1RE_0RG0RA_---1RD_1LG0LA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3623_21 : ~halts (TM_from_str "1RB0RC_1LC1RD_1RA0LB_1LE1LF_0RC0LF_0LA1LG_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LD_1LA0RB_1RE1RF_0LC0RF_0RA1RG_---0RD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3623_22 : ~halts (TM_from_str "1RB0RC_1LC1RE_1LD0LC_1LA1LG_---0RF_0RA0LF_1RF1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LE_1RD0RC_1RA1RG_---0LF_0LA0RF_1LF1RC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3623_23 : ~halts (TM_from_str "1RB0RC_1LC1RG_0LE1LD_0LE1LB_1RF1LD_0RA0LD_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LG_0RE1RD_0RE1RB_1LF1RD_0LA0RD_---0LF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3623_24 : ~halts (TM_from_str "1RB0RC_1RC0LD_1LB1RE_1LA0LE_1RF1RC_0RG1RA_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC0RD_1RB1LE_1RA0RE_1LF1LC_0LG1LA_1LC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
