(* CTL7D_6540.v — 12 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6540) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6540_00 : ~halts (TM_from_str "1RB1RE_0LC0RG_1LD1RD_1LE0LF_1RF1LB_0LF0RA_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC0LG_1RD1LD_1RE0RF_1LF1RB_0RF0LA_---0LE") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6540_01 : ~halts (TM_from_str "1RB1RE_0RC1RG_1LC1LD_0LE1LD_0LF0RF_1RA0LE_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC1LG_1RC1RD_0RE1RD_0RF0LF_1LA0RE_---0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6540_02 : ~halts (TM_from_str "1RB1RE_1LC0LA_1LE0RD_1RC1RD_1RG1LF_0LC0LF_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RA_1RE0LD_1LC1LD_1LG1RF_0RC0RF_---1LA") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6540_03 : ~halts (TM_from_str "1RB1RE_1LC0LF_0RA1LD_1LB1LG_1RA1LB_1LE1RC_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RF_0LA1RD_1RB1RG_1LA1RB_1RE1LC_---0RB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6540_04 : ~halts (TM_from_str "1RB1RE_1LC0RF_1LE1RD_0LF0RC_0LF---_1RG0LD_0LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LF_1RE1LD_0RF0LC_0RF---_1LG0RD_0RG1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6540_05 : ~halts (TM_from_str "1RB1RE_1RC0LC_1LB1LD_0RB0RA_1RF---_0RG0RB_1LD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0RC_1RB1RD_0LB0LA_1LF---_0LG0LB_1RD0RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6540_06 : ~halts (TM_from_str "1RB1RE_1RC1LG_1LD1RF_1RA1LE_1RF0LB_---0RD_1LB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC1RG_1RD1LF_1LA1RE_1LF0RB_---0LD_1RB0LE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6540_07 : ~halts (TM_from_str "1RB1RF_0LC0LG_0RE1LD_0LC0LB_1RA---_0RG1RB_1LB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC0RG_0LE1RD_0RC0RB_1LA---_0LG1LB_1RB0LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6540_08 : ~halts (TM_from_str "1RB1RF_1LC0RG_---1LD_1LE0LA_1RF0LB_0LD0RA_0LF0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LG_---1RD_1RE0RA_1LF0RB_0RD0LA_0RF0RG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6540_09 : ~halts (TM_from_str "1RB1RF_1RC1RF_0LD0LE_0RA1LC_0LD0RE_0RG---_1LC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1LF_0RD0RE_0LA1RC_0RD0LE_0LG---_1RC1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6540_10 : ~halts (TM_from_str "1RB1RG_0RC0RF_1LC1LD_0LE---_1LA0LF_1RG0LD_0RB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0LF_1RC1RD_0RE---_1RA0RF_1LG0RD_0LB0LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6540_11 : ~halts (TM_from_str "1RB1RG_1LC1RC_0RA0LD_0LE0LB_1LF1LB_1LB---_0RA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LC_0LA0RD_0RE0RB_1RF1RB_1RB---_0LA0LG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
