(* CTL7D_6442.v — 16 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6442) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6442_00 : ~halts (TM_from_str "1RB1RA_1RC0RB_0RD0LF_1LC0RE_1LF0LA_1LG1LE_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LB_0LD0RF_1RC0LE_1RF0RA_1RG1RE_1RE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6442_01 : ~halts (TM_from_str "1RB1RB_1RC0RG_1LD1RD_1RE1RC_1LF1LE_0RA0LF_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC0LG_1RD1LD_1LE1LC_1RF1RE_0LA0RF_---1LA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6442_02 : ~halts (TM_from_str "1RB1RB_1RC0RG_1RD0LD_1RE1RC_1LF1LE_0RA0LF_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC0LG_1LD0RD_1LE1LC_1RF1RE_0LA0RF_---1LA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6442_03 : ~halts (TM_from_str "1RB1RC_0RC1RF_1LC1LD_1LE1RG_0RB1LG_---1RB_0LE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC1LF_1RC1RD_1RE1LG_0LB1RG_---1LB_0RE0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6442_04 : ~halts (TM_from_str "1RB1RC_1LB1LC_1LD0RA_1RE1LF_1RA0LC_0LE0LG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RB1RC_1RD0LA_1LE1RF_1LA0RC_0RE0RG_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6442_05 : ~halts (TM_from_str "1RB1RC_1LC1RF_1LD1LB_0RE1LF_1RC1RE_0RG0RA_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1LF_1RD1RB_0LE1RF_1LC1LE_0LG0LA_---0RC") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6442_06 : ~halts (TM_from_str "1RB1RD_0RC0LF_1LC1RD_1RE0RD_1LB1RA_1LE1LG_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC0RF_1RC1LD_1LE0LD_1RB1LA_1RE1RG_---0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6442_07 : ~halts (TM_from_str "1RB1RD_1LC0LB_0LA0RD_1RG0LE_1LF---_0RC1LB_0LF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RB_0RA0LD_1LG0RE_1RF---_0LC1RB_0RF0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6442_08 : ~halts (TM_from_str "1RB1RD_1LC0LF_1LE1RA_1RE0RD_1LF0LG_1LC1LA_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RF_1RE1LA_1LE0LD_1RF0RG_1RC1RA_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6442_09 : ~halts (TM_from_str "1RB1RE_0LB1LC_1LD---_0LE0LC_1LF0LA_1RG0RF_1LE1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RB1RC_1RD---_0RE0RC_1RF0RA_1LG0LF_1RE1LE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6442_10 : ~halts (TM_from_str "1RB1RE_0LB1RC_1RD1RG_1RE---_0RF0RE_1LF1LA_1LB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RB1LC_1LD1LG_1LE---_0LF0LE_1RF1RA_1RB0LG") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6442_11 : ~halts (TM_from_str "1RB1RE_0LC0RF_0RB0LD_1LE1LA_1LC0RA_1RE1RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC0LF_0LB0RD_1RE1RA_1RC0LA_1LE1LG_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6442_12 : ~halts (TM_from_str "1RB1RE_1LC1RA_1LF1LD_1RB0RF_1RD0RG_0RA0LC_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LA_1RF1RD_1LB0LF_1LD0LG_0LA0RC_1LF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6442_13 : ~halts (TM_from_str "1RB1RF_0RC0LC_1LC0LD_1RE0LG_1RA1RA_---0RG_0RD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0RC_1RC0RD_1LE0RG_1LA1LA_---0LG_0LD1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6442_14 : ~halts (TM_from_str "1RB1RF_1RC1LE_1RD0LD_1LD1LB_1LG1RA_0RC0RF_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1RE_1LD0RD_1RD1RB_1RG1LA_0LC0LF_1LF---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6442_15 : ~halts (TM_from_str "1RB1RG_1RC0RA_1LD1RE_0RB1LC_---0LF_0RA0LD_1RF1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LA_1RD1LE_0LB1RC_---0RF_0LA0RD_1LF1LG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
