(* CTL7D_3845.v — 13 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3845) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3845_00 : ~halts (TM_from_str "1RB1RG_1LC1LB_1LD0LB_1RE---_0RB1RF_0LA1RG_0RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RB_1RD0RB_1LE---_0LB1LF_0RA1LG_0LA1LE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3845_01 : ~halts (TM_from_str "1RB1RG_1LC1LB_1RD0RB_0RE0LD_1RF0LB_0RA---_0RE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RB_1LD0LB_0LE0RD_1LF0RB_0LA---_0LE1LG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3845_02 : ~halts (TM_from_str "1RB1RG_1LC1LE_1RE0LD_1LC0LC_1RF0RC_1LD0RA_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RE_1LE0RD_1RC0RC_1LF0LC_1RD0LA_0RD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3845_03 : ~halts (TM_from_str "1RB1RG_1LC1LF_1LD0LB_0RE1LE_0RA1RF_1RE0RC_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RF_1RD0RB_0LE1RE_0LA1LF_1LE0LC_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3845_04 : ~halts (TM_from_str "1RB1RG_1LC1LG_---1LD_1LE1RA_0LF0LE_1RF1LC_0LD0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RG_---1RD_1RE1LA_0RF0RE_1LF1RC_0RD0LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3845_05 : ~halts (TM_from_str "1RB1RG_1LC1RA_---0LD_0RA1LE_1LG1LF_0RA1RC_0RC1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LA_---0RD_0LA1RE_1RG1RF_0LA1LC_0LC1RD") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3845_06 : ~halts (TM_from_str "1RB1RG_1LC1RB_0LA0LD_1RE0LD_0RF1RG_0RB1RD_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LB_0RA0RD_1LE0RD_0LF1LG_0LB1LD_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3845_07 : ~halts (TM_from_str "1RB1RG_1RC---_1RD0LF_1LE0RE_1RA1LC_0LA0LC_1LE1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC---_1LD0RF_1RE0LE_1LA1RC_0RA0RC_1RE1RD") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3845_08 : ~halts (TM_from_str "1RB1RG_1RC0LD_1RD0LF_1RE0RC_1LF1RA_1LC0LC_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RD_1LD0RF_1LE0LC_1RF1LA_1RC0RC_1RF---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3845_09 : ~halts (TM_from_str "1RB1RG_1RC0LD_1RD0RE_0LE0LG_0RG1RF_1LB---_1RA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RD_1LD0LE_0RE0RG_0LG1LF_1RB---_1LA1RD") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3845_10 : ~halts (TM_from_str "1RB1RG_1RC0LF_0RD1RA_1LE---_1RF1LE_0RA1LG_0RG0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RF_0LD1LA_1RE---_1LF1RE_0LA1RG_0LG0RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3845_11 : ~halts (TM_from_str "1RB1RG_1RC0LF_1RD1LA_1LE0RB_1RG1LD_0LC0LD_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RF_1LD1RA_1RE0LB_1LG1RD_0RC0RD_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3845_12 : ~halts (TM_from_str "1RB1RG_1RC0RE_1LD1RG_0LE0LD_1RF1LC_1RE---_0RC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LE_1RD1LG_0RE0RD_1LF1RC_1LE---_0LC0LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
