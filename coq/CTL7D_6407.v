(* CTL7D_6407.v — 16 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6407) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6407_00 : ~halts (TM_from_str "1RB1RC_1LA0LB_1LB0RD_1RE0RG_0RF1LC_0RC---_1LG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA0RB_1RB0LD_1LE0LG_0LF1RC_0LC---_1RG0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6407_01 : ~halts (TM_from_str "1RB1RC_1LB1LC_1LD0RA_1RE1LF_1RA0LC_0LE0LG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RB1RC_1RD0LA_1LE1RF_1LA0RC_0RE0RG_0LE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6407_02 : ~halts (TM_from_str "1RB1RC_1RC0LD_1LD1RE_1LC1LA_1RG1LF_0RB0RF_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0RD_1RD1LE_1RC1RA_1LG1RF_0LB0LF_0RF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6407_03 : ~halts (TM_from_str "1RB1RD_0LB1LC_0LD0LE_0RA1LF_0RD---_0LG0RD_1RD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0RB1RC_0RD0RE_0LA1RF_0LD---_0RG0LD_1LD0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6407_04 : ~halts (TM_from_str "1RB1RD_0LB1LC_0LD0RA_0RA1LE_0LF0LG_1RA0LC_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0RB1RC_0RD0LA_0LA1RE_0RF0RG_1LA0RC_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6407_05 : ~halts (TM_from_str "1RB1RD_1LC0RB_1LE1LD_1RE1RF_0LC1RC_---1RG_1LB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LB_1RE1RD_1LE1LF_0RC1LC_---1LG_1RB1LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6407_06 : ~halts (TM_from_str "1RB1RD_1LC0RD_0LE1RB_0RB1LA_1LF---_0LG0LA_0LC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LD_0RE1LB_0LB1RA_1RF---_0RG0RA_0RC0LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6407_07 : ~halts (TM_from_str "1RB1RD_1LC1LF_0LC1RA_1LE---_1LE0LC_0RG0RF_1RE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RF_0RC1LA_1RE---_1RE0RC_0LG0LF_1LE0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6407_08 : ~halts (TM_from_str "1RB1RD_1RC0LC_1LC1LA_1RE0LA_0RG1LF_0LE0RF_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RC_1RC1RA_1LE0RA_0LG1RF_0RE0LF_0LB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6407_09 : ~halts (TM_from_str "1RB1RE_0LC1LD_0LF1RD_0RE1RD_1LF0RD_0LG---_1LB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC1RD_0RF1LD_0LE1LD_1RF0LD_0RG---_1RB1RA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6407_10 : ~halts (TM_from_str "1RB1RE_0RC0LF_0RD---_1RE1LF_1LF1RC_1LG1LA_0RD0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0RF_0LD---_1LE1RF_1RF1LC_1RG1RA_0LD0LG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6407_11 : ~halts (TM_from_str "1RB1RE_1LC1RA_1LD1LC_1RB0RC_---1RF_0RD0LG_0RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LA_1RD1RC_1LB0LC_---1LF_0LD0RG_0LA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6407_12 : ~halts (TM_from_str "1RB1RF_0LC1RE_0RB1LD_1LC0LE_0RA1RB_1RA0RG_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC1LE_0LB1RD_1RC0RE_0LA1LB_1LA0LG_---1LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6407_13 : ~halts (TM_from_str "1RB1RF_0RC1LB_1RD0RA_1LE0LD_1RB1LC_1RG1RE_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC1RB_1LD0LA_1RE0RD_1LB1RC_1LG1LE_1RA---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6407_14 : ~halts (TM_from_str "1RB1RF_0RC1LE_0RD1LC_1LB1RD_1LF0LB_0LG---_0LA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC1RE_0LD1RC_1RB1LD_1RF0RB_0RG---_0RA0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6407_15 : ~halts (TM_from_str "1RB1RG_0RC1RF_1LD1RA_0LE---_0LB1LB_1LE0RF_0LB1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC1LF_1RD1LA_0RE---_0RB1RB_1RE0LF_0RB1LC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
