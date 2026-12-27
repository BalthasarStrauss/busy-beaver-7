(* CTL7D_5419.v — 10 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5419) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5419_00 : ~halts (TM_from_str "1RB1RG_0LC0LA_0RD1LB_1RE1RD_0RA0RF_1LC1RE_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC0RA_0LD1RB_1LE1LD_0LA0LF_1RC1LE_1RB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5419_01 : ~halts (TM_from_str "1RB1RG_0LC0RD_1RC1LB_1RA0RE_1LF---_0LG---_0LB0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC0LD_1LC1RB_1LA0LE_1RF---_0RG---_0RB0LC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5419_02 : ~halts (TM_from_str "1RB1RG_0RC0LD_1RD0LF_1LE0RC_0LB1RC_0RG1LD_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0RD_1LD0RF_1RE0LC_0RB1LC_0LG1RD_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5419_03 : ~halts (TM_from_str "1RB1RG_1LC0LF_0RD1LB_---1RE_1RA0RD_1LC1LG_1LB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RF_0LD1RB_---1LE_1LA0LD_1RC1RG_1RB0LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5419_04 : ~halts (TM_from_str "1RB1RG_1LC0RD_0RE1LD_0LC0LB_0RF1RC_1RA0LE_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LD_0LE1RD_0RC0RB_0LF1LC_1LA0RE_1LD---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5419_05 : ~halts (TM_from_str "1RB1RG_1LC1LG_0RE1LD_1LC0LB_---1RF_1RA0RE_1LD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RG_0LE1RD_1RC0RB_---1LF_1LA0LE_1RD0LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5419_06 : ~halts (TM_from_str "1RB1RG_1LC1RE_0LD1LB_1RE0LG_1RF0RA_---0RA_0RB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LE_0RD1RB_1LE0RG_1LF0LA_---0LA_0LB1LG") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5419_07 : ~halts (TM_from_str "1RB1RG_1LC1RF_1LE1LD_0LE0LB_0RA1LC_0RC1RE_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LF_1RE1RD_0RE0RB_0LA1RC_0LC1LE_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5419_08 : ~halts (TM_from_str "1RB1RG_1RC1RF_0LD0LB_0RA1LE_1LD1LC_0LD1RD_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1LF_0RD0RB_0LA1RE_1RD1RC_0RD1LD_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5419_09 : ~halts (TM_from_str "1RB1RG_1RC1RF_0LD0LB_0RA1LE_1LD1LC_0RF1RD_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1LF_0RD0RB_0LA1RE_1RD1RC_0LF1LD_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
