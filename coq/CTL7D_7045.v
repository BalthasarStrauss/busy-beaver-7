(* CTL7D_7045.v — 13 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 7045) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7045_00 : ~halts (TM_from_str "1RB1RD_1LC0LC_---1RA_1LE0RF_1LD1LA_---0RG_0RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RC_---1LA_1RE0LF_1RD1RA_---0LG_0LE0RE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_7045_01 : ~halts (TM_from_str "1RB1RD_1LC0LC_1LF0RD_1RG1RE_0RB---_1RA0LB_0RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RC_1RF0LD_1LG1LE_0LB---_1LA0RB_0LA0LF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_7045_02 : ~halts (TM_from_str "1RB1RD_1LC1LB_1LD0LB_0RA1RE_1LC1RF_0RG1RD_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RB_1RD0RB_0LA1LE_1RC1LF_0LG1LD_---1RD") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7045_03 : ~halts (TM_from_str "1RB1RD_1LC1LE_1RB0LD_0RE0LC_1RA1RF_1RG0RB_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RE_1LB0RD_0LE0RC_1LA1LF_1LG0LB_0LC---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_7045_04 : ~halts (TM_from_str "1RB1RD_1LC1RG_1LF1LD_0RE0RB_---1LB_1RB0LB_1RD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LG_1RF1RD_0LE0LB_---1RB_1LB0RB_1LD0LA") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7045_05 : ~halts (TM_from_str "1RB1RD_1RC0LA_1LC1LA_0LG0RE_---0RF_0RC0LG_1LC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RA_1RC1RA_0RG0LE_---0LF_0LC0RG_1RC1LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7045_06 : ~halts (TM_from_str "1RB1RE_1LC0RA_1LA0LD_0LE0LG_0RF1LB_1RA0LC_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LA_1RA0RD_0RE0RG_0LF1RB_1LA0RC_0RC---") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_7045_07 : ~halts (TM_from_str "1RB1RF_1LC0LC_1RE1LD_0RB0RF_1RA0RG_0RB0LB_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RC_1LE1RD_0LB0LF_1LA0LG_0LB0RB_0LC---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7045_08 : ~halts (TM_from_str "1RB1RF_1LC0LE_0LD0LB_0RE0LG_0RA1RA_1RD0RE_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RE_0RD0RB_0LE0RG_0LA1LA_1LD0LE_---1LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7045_09 : ~halts (TM_from_str "1RB1RG_1LC---_1RF0RD_1RA1LE_1LC0LE_0RA1RA_1LD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC---_1LF0LD_1LA1RE_1RC0RE_0LA1LA_1RD0LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_7045_10 : ~halts (TM_from_str "1RB1RG_1LC1RF_---0LD_1RE0LG_0LB0LF_1RA0RA_1LE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LF_---0RD_1LE0RG_0RB0RF_1LA0LA_1RE0RB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7045_11 : ~halts (TM_from_str "1RB1RG_1RC0LF_0RD1LG_0RE0RG_1LF---_0LB1LF_1LB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RF_0LD1RG_0LE0LG_1RF---_0RB1RF_1RB1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7045_12 : ~halts (TM_from_str "1RB1RG_1RC1LE_1LD0RF_1RG1LB_1RE1LD_---0RG_1RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1RE_1RD0LF_1LG1RB_1LE1RD_---0LG_1LA0RB") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
