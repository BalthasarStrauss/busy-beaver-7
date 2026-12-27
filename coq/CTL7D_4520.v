(* CTL7D_4520.v — 14 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4520) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4520_00 : ~halts (TM_from_str "1RB1LC_1LA1RG_1LD1LD_1LE0LF_1RD---_1LF1LB_0RD0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LG_1RD1RD_1RE0RF_1LD---_1RF1RB_0LD0LG") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4520_01 : ~halts (TM_from_str "1RB1LC_1LA1RG_1RA1LD_1LE0LF_1RD---_1LF1LB_0RD0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LG_1LA1RD_1RE0RF_1LD---_1RF1RB_0LD0LG") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4520_02 : ~halts (TM_from_str "1RB1LC_1LC0LG_0LE0RD_1LG0LB_1RF---_0RF1RD_0RC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0RG_0RE0LD_1RG0RB_1LF---_0LF1LD_0LC1RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4520_03 : ~halts (TM_from_str "1RB1LE_1RC1LA_1LD0RD_1RG0LA_0LF0RB_0RC1LG_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1RA_1RD0LD_1LG0RA_0RF0LB_0LC1RG_---1RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4520_04 : ~halts (TM_from_str "1RB1LF_1LC0LF_0RE0LD_0LE0LC_1RA0RG_---1RE_0RA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0RF_0LE0RD_0RE0RC_1LA0LG_---1LE_0LA0LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4520_05 : ~halts (TM_from_str "1RB1LF_1RC0LA_0RD0RB_1LD1RE_0LG1LB_1RF1LE_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0RA_0LD0LB_1RD1LE_0RG1RB_1LF1RE_---1LA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4520_06 : ~halts (TM_from_str "1RB1LG_0RC0RB_0LD0RF_1LE---_0LA1LD_1LA0LG_1LG0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0LB_0RD0LF_1RE---_0RA1RD_1RA0RG_1RG0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4520_07 : ~halts (TM_from_str "1RB1LG_1RC0RB_1RD0LA_0LE0RF_0RA1LD_---0LD_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0LB_1LD0RA_0RE0LF_0LA1RD_---0RD_1RE---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4520_08 : ~halts (TM_from_str "1RB1LG_1RC0RC_1LD0RF_0RB0LE_0LA1LE_1RG0LA_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0LC_1RD0LF_0LB0RE_0RA1RE_1LG0RA_---1RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4520_09 : ~halts (TM_from_str "1RB1LG_1RC0RF_1LD1LD_0LE1LD_1RA0LC_0RA0RE_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0LF_1RD1RD_0RE1RD_1LA0RC_0LA0LE_1LC---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4520_10 : ~halts (TM_from_str "1RB1RE_1RC---_0LD0RA_0RE1LD_0RG0LF_1RF0LG_1LE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC---_0RD0LA_0LE1RD_0LG0RF_1LF0RG_1RE0RA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4520_11 : ~halts (TM_from_str "1RB1RE_1RC1RA_1LD0LF_1RB1LE_1LG0LD_1LB1LC_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC1LA_1RD0RF_1LB1RE_1RG0RD_1RB1RC_---0LB") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4520_12 : ~halts (TM_from_str "1RB1RF_1LC0RA_1LD0LB_0RE1LB_---1RF_0RC0RG_0RD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LA_1RD0RB_0LE1RB_---1LF_0LC0LG_0LD1LA") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4520_13 : ~halts (TM_from_str "1RB1RG_1LC0RA_1LD0LC_0LE1LA_1LF1LC_0RB---_1LD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LA_1RD0RC_0RE1RA_1RF1RC_0LB---_1RD0RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
