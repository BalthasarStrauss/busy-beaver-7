(* CTL7D_6189.v — 14 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6189) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6189_00 : ~halts (TM_from_str "1RB1LE_0RC1RB_1LD0RB_1LA0LG_1LF0LF_0LC0LA_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LB_1RD0LB_1RA0RG_1RF0RF_0RC0RA_---1LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6189_01 : ~halts (TM_from_str "1RB1LE_1LB1LC_1LD0RE_1RA0LF_1LB1RC_0LG---_0RG1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RB1RC_1RD0LE_1LA0RF_1RB1LC_0RG---_0LG1LE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6189_02 : ~halts (TM_from_str "1RB1LE_1RC0RE_1LD1LG_0LD1RA_0RF0RB_0RC1LF_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LE_1RD1RG_0RD1LA_0LF0LB_0LC1RF_1RE---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6189_03 : ~halts (TM_from_str "1RB1RA_0LC0RG_1LD0RC_1LE---_0RA0LF_0LG1LG_1LB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RC0LG_1RD0LC_1RE---_0LA0RF_0RG1RG_1RB0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6189_04 : ~halts (TM_from_str "1RB1RA_0RC0RB_1RD0LD_1LD1LE_1RC0LF_0LG1RA_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0LB_1LD0RD_1RD1RE_1LC0RF_0RG1LA_1RA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6189_05 : ~halts (TM_from_str "1RB1RA_1LC0LG_0RF0LD_0RD1LE_1LB0LC_1RB1RA_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0RG_0LF0RD_0LD1RE_1RB0RC_1LB1LA_---0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6189_06 : ~halts (TM_from_str "1RB1RA_1RC0RD_1LD---_0RE0RB_0RF1LC_1LG0LA_0LG1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LD_1RD---_0LE0LB_0LF1RC_1RG0RA_0RG1LF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6189_07 : ~halts (TM_from_str "1RB1RB_0RC0LE_1LD---_0LD1RA_1LE0RF_0RG1LC_0RB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_0LC0RE_1RD---_0RD1LA_1RE0LF_0LG1RC_0LB1RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6189_08 : ~halts (TM_from_str "1RB1RC_1LB1LA_0RD0RC_0RE0LB_1LF1RG_0LF1RD_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RB1RA_0LD0LC_0LE0RB_1RF1LG_0RF1LD_0LB---") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6189_09 : ~halts (TM_from_str "1RB1RD_1RC1RA_1LD0LB_1RF0LE_1LA1LF_0RG0LD_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1LA_1RD0RB_1LF0RE_1RA1RF_0LG0RD_---1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6189_10 : ~halts (TM_from_str "1RB1RE_1LC0LE_1RD0RC_1LB1LA_1LF1RB_1LG---_0LB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RE_1LD0LC_1RB1RA_1RF1LB_1RG---_0RB0RF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6189_11 : ~halts (TM_from_str "1RB1RF_1LC0RG_0RE0LD_1LB1LG_0LC0RA_1RG---_1RE1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LG_0LE0RD_1RB1RG_0RC0LA_1LG---_1LE1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6189_12 : ~halts (TM_from_str "1RB1RG_1LC0LF_0LB1RD_1RA1RE_1LB0RE_0RC1LF_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RF_0RB1LD_1LA1LE_1RB0LE_0LC1RF_1LE---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6189_13 : ~halts (TM_from_str "1RB1RG_1RC1LB_1RD1RA_1LE0LF_---1LD_0RA1LF_0RC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1RB_1LD1LA_1RE0RF_---1RD_0LA1RF_0LC0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
