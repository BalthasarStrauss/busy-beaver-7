(* CTL7D_6978.v — 9 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6978) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6978_00 : ~halts (TM_from_str "1RB1RD_1RC1RB_1LC1LA_0RE0LA_---0RF_0RC0LG_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1LB_1RC1RA_0LE0RA_---0LF_0LC0RG_0RF---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6978_01 : ~halts (TM_from_str "1RB1RE_1LC1RE_1LA0LD_0LE1LB_0RF0LB_1RG---_0RA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LE_1RA0RD_0RE1RB_0LF0RB_1LG---_0LA0LG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6978_02 : ~halts (TM_from_str "1RB1RF_0LC0RF_0LA1LD_1LE1LC_1LF---_1RG1RA_0LD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC0LF_0RA1RD_1RE1RC_1RF---_1LG1LA_0RD0LB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6978_03 : ~halts (TM_from_str "1RB1RF_0RC1RF_1LD1RC_0LD0LE_1LA1RB_0RB0RG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC1LF_1RD1LC_0RD0RE_1RA1LB_0LB0LG_0RD---") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6978_04 : ~halts (TM_from_str "1RB1RF_1LC0RE_0RD0LB_---1RA_1LF1RG_1LB1RA_0RC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LE_0LD0RB_---1LA_1RF1LG_1RB1LA_0LC0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6978_05 : ~halts (TM_from_str "1RB1RF_1LC1LB_1RD0LC_0LB0RE_---0RA_1LG0RF_1RG1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RB_1LD0RC_0RB0LE_---0LA_1RG0LF_1LG1RD") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6978_06 : ~halts (TM_from_str "1RB1RF_1LC1RB_0LG0LD_1RE1LD_1RA0RB_1RD1RA_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LB_0RG0RD_1LE1RD_1LA0LB_1LD1LA_---0RB") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6978_07 : ~halts (TM_from_str "1RB1RG_1LC0RD_1LF0LD_0LE0RA_1LB---_0RA1LF_1RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LD_1RF0RD_0RE0LA_1RB---_0LA1RF_1LA0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6978_08 : ~halts (TM_from_str "1RB1RG_1RC1RE_1RD1RA_1LE0LE_1RA0LF_1RC1LE_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1LE_1LD1LA_1RE0RE_1LA0RF_1LC1RE_0LC---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
