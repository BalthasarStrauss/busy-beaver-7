(* CTL7D_6299.v — 12 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6299) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6299_00 : ~halts (TM_from_str "1RB1RB_1LC0RB_0RA0LD_1LE1LA_1RB0LF_0LC1LG_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC0LB_0LA0RD_1RE1RA_1LB0RF_0RC1RG_1RB---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6299_01 : ~halts (TM_from_str "1RB1RC_0LA1LF_0RD0LG_1LE---_0LE1RA_0RC0RF_1LG0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RA1RF_0LD0RG_1RE---_0RE1LA_0LC0LF_1RG0RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6299_02 : ~halts (TM_from_str "1RB1RC_0RC0LD_1RD0RE_1LD1LA_1RF---_0RG1LF_0RB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC0RD_1LD0LE_1RD1RA_1LF---_0LG1RF_0LB0LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6299_03 : ~halts (TM_from_str "1RB1RD_0RC1LE_1RD0RF_1LB1RF_0LB0LD_0RA1RG_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC1RE_1LD0LF_1RB1LF_0RB0RD_0LA1LG_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6299_04 : ~halts (TM_from_str "1RB1RE_0RC0RA_1LD0LF_1RA0RD_1LF1RG_0RD0LC_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0LA_1RD0RF_1LA0LD_1RF1LG_0LD0RC_0LC---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6299_05 : ~halts (TM_from_str "1RB1RE_0RC1LG_1LD0LD_0RA0LB_1LD1LF_1RE1RF_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC1RG_1RD0RD_0LA0RB_1RD1RF_1LE1LF_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6299_06 : ~halts (TM_from_str "1RB1RE_1LB0LC_1RA1LD_0LG1LC_1RA0LF_0RE1LF_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RB0RC_1LA1RD_0RG1RC_1LA0RF_0LE1RF_1LF---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6299_07 : ~halts (TM_from_str "1RB1RE_1LC0LA_1RF0LD_1LE1LF_1RA1RC_0RG0LC_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RA_1LF0RD_1RE1RF_1LA1LC_0LG0RC_---1LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6299_08 : ~halts (TM_from_str "1RB1RE_1RC0LC_1LD0RG_1LD1LA_---0RF_0RB0RF_0LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0RC_1RD0LG_1RD1RA_---0LF_0LB0LF_0RG1LA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6299_09 : ~halts (TM_from_str "1RB1RF_0LC1LF_0LD1LC_0RE0LD_0RA---_1RG0LB_0LF1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC1RF_0RD1RC_0LE0RD_0LA---_1LG0RB_0RF1LE") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6299_10 : ~halts (TM_from_str "1RB1RG_1LC1RE_0RE1LD_1LC0LD_---0RF_1RD1RA_1LB1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LE_0LE1RD_1RC0RD_---0LF_1LD1LA_1RB1RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6299_11 : ~halts (TM_from_str "1RB1RG_1RC0LE_1RD---_0LE1RA_0RD0LF_1LG0RC_1LE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RE_1LD---_0RE1LA_0LD0RF_1RG0LC_1RE0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
