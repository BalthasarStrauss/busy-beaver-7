(* CTL7D_6982.v — 11 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6982) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6982_00 : ~halts (TM_from_str "1RB1RC_0LA0RB_1RD1LE_0RE1LB_0LF0RF_1LC0LG_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RA0LB_1LD1RE_0LE1RB_0RF0LF_1RC0RG_1RE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6982_01 : ~halts (TM_from_str "1RB1RC_0LA0RG_0RD0LF_0RE0LF_1LE1LC_1RA0LF_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RA0LG_0LD0RF_0LE0RF_1RE1RC_1LA0RF_---1LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6982_02 : ~halts (TM_from_str "1RB1RC_0LC0RA_1LE1RD_1LB0RF_1RA0LB_1LD0RG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RC0LA_1RE1LD_1RB0LF_1LA0RB_1RD0LG_0RC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6982_03 : ~halts (TM_from_str "1RB1RD_1RC0LD_1LC1LD_1RB1RE_0LA0RF_---0RG_0RC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RD_1RC1RD_1LB1LE_0RA0LF_---0LG_0LC0RC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6982_04 : ~halts (TM_from_str "1RB1RD_1RC0LG_1LC1LA_0RG0RE_---0RF_0RC0LD_0LC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RG_1RC1RA_0LG0LE_---0LF_0LC0RD_0RC1LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6982_05 : ~halts (TM_from_str "1RB1RE_1LC0LE_1LA1LD_1LE0LD_0LF0LC_1RG---_0RG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RE_1RA1RD_1RE0RD_0RF0RC_1LG---_0LG0LB") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6982_06 : ~halts (TM_from_str "1RB1RE_1LC1RA_1LF1LD_0RB0LF_1RB0RB_1RG0LE_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LA_1RF1RD_0LB0RF_1LB0LB_1LG0RE_---0LB") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6982_07 : ~halts (TM_from_str "1RB1RE_1LC1RF_1RA0LD_1LC1LD_0RA1RB_0RG1RE_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LF_1LA0RD_1RC1RD_0LA1LB_0LG1LE_---1RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6982_08 : ~halts (TM_from_str "1RB1RE_1RC0RA_1RD0RG_1RE0LF_1LF0LD_1RE1LA_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0LA_1LD0LG_1LE0RF_1RF0RD_1LE1RA_1LD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6982_09 : ~halts (TM_from_str "1RB1RG_0RC1RD_1LD---_1LE0LF_0RB0LC_0RE1LG_0RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC1LD_1RD---_1RE0RF_0LB0RC_0LE1RG_0LA0LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6982_10 : ~halts (TM_from_str "1RB1RG_1LB0LC_1LD1LB_0LE---_1RF1LA_1RA0RF_0RF1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RB0RC_1RD1RB_0RE---_1LF1RA_1LA0LF_0LF1RC") (RWL_mod_FAR 20000 10000 2 3200 2 3 3 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
