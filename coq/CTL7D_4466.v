(* CTL7D_4466.v — 11 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4466) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4466_00 : ~halts (TM_from_str "1RB1LF_1RC0LA_0RD0RB_1LD1RE_0LG1LB_1LB1LE_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0RA_0LD0LB_1RD1LE_0RG1RB_1RB1RE_---1LA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4466_01 : ~halts (TM_from_str "1RB1LF_1RC1LC_0RD0LA_1LE0RB_1RB---_1LF0LG_0LE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1RC_0LD0RA_1RE0LB_1LB---_1RF0RG_0RE1RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4466_02 : ~halts (TM_from_str "1RB1LG_1RC0LA_0RD1RC_1RE0RF_1LF---_1RC1RA_1LB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0RA_0LD1LC_1LE0LF_1RF---_1LC1LA_1RB1RA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4466_03 : ~halts (TM_from_str "1RB1LG_1RC1LE_1LD0RF_0RF0LB_0LA1LB_1RG0LA_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1RE_1RD0LF_0LF0RB_0RA1RB_1LG0RA_---1RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4466_04 : ~halts (TM_from_str "1RB1RB_1RC0RE_1RD1RA_1LE1RG_0LF1LE_0RC1LF_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC0LE_1LD1LA_1RE1LG_0RF1RE_0LC1RF_---0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4466_05 : ~halts (TM_from_str "1RB1RD_1LC0LD_---0LD_1RA1RE_0RF1LB_1RA0LG_1LF0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RD_---0RD_1LA1LE_0LF1RB_1LA0RG_1RF0RE") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4466_06 : ~halts (TM_from_str "1RB1RE_1LC1RB_0RA1LD_1LE1LG_0RF1RA_---1RA_0LD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LB_0LA1RD_1RE1RG_0LF1LA_---1LA_0RD0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4466_07 : ~halts (TM_from_str "1RB1RE_1LC1RF_1LD0LD_0RE1LC_0RB1RA_1RB0RG_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LF_1RD0RD_0LE1RC_0LB1LA_1LB0LG_---1LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4466_08 : ~halts (TM_from_str "1RB1RF_0RC---_1RD1LE_1LC1RG_0LA0LE_1RF0LC_0RG1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC---_1LD1RE_1RC1LG_0RA0RE_1LF0RC_0LG1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4466_09 : ~halts (TM_from_str "1RB1RF_1LC0RA_0RD0LB_---1RE_1LF0RA_0RC1LG_1LC1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LA_0LD0RB_---1LE_1RF0LA_0LC1RG_1RC1LD") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4466_10 : ~halts (TM_from_str "1RB1RG_0RC0RF_0LD0RC_0LE0LF_0RA1LF_1LD1RE_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0LF_0RD0LC_0RE0RF_0LA1RF_1RD1LE_---0LB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
