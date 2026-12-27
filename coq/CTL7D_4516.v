(* CTL7D_4516.v — 17 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4516) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4516_00 : ~halts (TM_from_str "1RB1RA_1LC1RD_0RD0LC_1LE0LF_0RA0RB_---1LG_1LD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LD_0LD0RC_1RE0RF_0LA0LB_---1RG_1RD1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4516_01 : ~halts (TM_from_str "1RB1RB_1RC0RG_0LD0LF_1RE1LD_---0RF_1RG0LC_1RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC0LG_0RD0RF_1LE1RD_---0LF_1LG0RC_1LA0LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4516_02 : ~halts (TM_from_str "1RB1RC_1LA0LA_0RC0RD_1LE0LG_0LE1LF_1LG0LF_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA0RA_0LC0LD_1RE0RG_0RE1RF_1RG0RF_0RB---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4516_03 : ~halts (TM_from_str "1RB1RC_1LA0RE_1LD0LC_1LA---_0RE0RF_1LG0LD_0LG1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA0LE_1RD0RC_1RA---_0LE0LF_1RG0RD_0RG1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4516_04 : ~halts (TM_from_str "1RB1RC_1LC---_1LG0LD_0RD1RE_1RF---_0RC0RG_0LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC---_1RG0RD_0LD1LE_1LF---_0LC0LG_0RA0RG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4516_05 : ~halts (TM_from_str "1RB1RD_1LC1RG_1RA1LB_0RD0RE_1RE0LF_1RC1LC_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LG_1LA1RB_0LD0LE_1LE0RF_1LC1RC_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4516_06 : ~halts (TM_from_str "1RB1RE_0RC0RB_1LD0LG_0LA1RB_1LF---_0RD1LC_1LG1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0LB_1RD0RG_0RA1LB_1RF---_0LD1RC_1RG1RE") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4516_07 : ~halts (TM_from_str "1RB1RF_0LC0RB_0LD1LD_1RE1LE_0RA0LB_1RG1RF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC0LB_0RD1RD_1LE1RE_0LA0RB_1LG1LF_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4516_08 : ~halts (TM_from_str "1RB1RF_1LC---_1RE1LD_0LC0LG_1RA0RC_1RD0RC_0RE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC---_1LE1RD_0RC0RG_1LA0LC_1LD0LC_0LE0RA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4516_09 : ~halts (TM_from_str "1RB1RF_1LC0LD_1LD0LC_1RB1LE_1RA0LE_0RF1RG_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RD_1RD0RC_1LB1RE_1LA0RE_0LF1LG_1LC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4516_10 : ~halts (TM_from_str "1RB1RF_1LC0RG_1LF0RD_0LD1LE_0LC0LE_1RA---_0RG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LG_1RF0LD_0RD1RE_0RC0RE_1LA---_0LG1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4516_11 : ~halts (TM_from_str "1RB1RF_1LC0RG_1RD0LD_1RE1LE_1RA0LC_0RC1RD_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LG_1LD0RD_1LE1RE_1LA0RC_0LC1LD_1LF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4516_12 : ~halts (TM_from_str "1RB1RF_1RC0RG_1LD0RD_1LE0LD_0RA0LC_1LE1RA_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0LG_1RD0LD_1RE0RD_0LA0RC_1RE1LA_0LD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4516_13 : ~halts (TM_from_str "1RB1RG_0RC1RC_1LD1LA_0LE0RB_0LE1LF_0LA0LF_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC1LC_1RD1RA_0RE0LB_0RE1RF_0RA0RF_---0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4516_14 : ~halts (TM_from_str "1RB1RG_1LC0RA_1LD0LC_1LE1LA_1LF0RG_0RA---_1LD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LA_1RD0RC_1RE1RA_1RF0LG_0LA---_1RD0RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4516_15 : ~halts (TM_from_str "1RB1RG_1LC1LA_0LC1LD_1LE0LD_1RF---_1LG0RB_0RG0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RA_0RC1RD_1RE0RD_1LF---_1RG0LB_0LG0LF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4516_16 : ~halts (TM_from_str "1RB1RG_1RC1LB_0RD1RD_1LE0RC_0LE1LF_0LA0RA_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1RB_0LD1LD_1RE0LC_0RE1RF_0RA0LA_1RB---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
