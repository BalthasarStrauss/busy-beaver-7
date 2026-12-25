(* CTL7D_122.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 122) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_122_00 : ~halts (TM_from_str "1RB1LA_1LC0RC_1RE0LD_1RA1LF_1LF0RG_---0LA_1LB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LC_1LE0RD_1LA1RF_1RF0LG_---0RA_1RB1LG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_122_01 : ~halts (TM_from_str "1RB1LA_1LC0RD_1LD0LC_0LE0LB_0RF---_0RG0RA_0LA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LD_1RD0RC_0RE0RB_0LF---_0LG0LA_0RA1LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_122_02 : ~halts (TM_from_str "1RB1LA_1LC0RE_---0LD_1LA0LE_1RF0LB_1LA1RG_0RF0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LE_---0RD_1RA0RE_1LF0RB_1RA1LG_0LF0LG") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_122_03 : ~halts (TM_from_str "1RB1LA_1LC0RE_---1LD_1RA0LG_1RF1LA_0RD0RF_1LD1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LE_---1RD_1LA0RG_1LF1RA_0LD0LF_1RD1RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_122_04 : ~halts (TM_from_str "1RB1LA_1LC0RE_1LD1LC_0LE1LB_0RA0LF_0LA1LG_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LE_1RD1RC_0RE1RB_0LA0RF_0RA1RG_1RA---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_122_05 : ~halts (TM_from_str "1RB1LA_1LC0RE_1LD1LC_0LE1LB_0RA0LF_0LA1LG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LE_1RD1RC_0RE1RB_0LA0RF_0RA1RG_1LA---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_122_06 : ~halts (TM_from_str "1RB1LA_1LC0RF_0LD0LC_0LE1RD_1RE0RB_0RG1RA_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LF_0RD0RC_0RE1LD_1LE0LB_0LG1LA_1RB---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_122_07 : ~halts (TM_from_str "1RB1LA_1LC0RG_0LD0LC_0LE0RB_1RE1LF_---1RD_1LE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LG_0RD0RC_0RE0LB_1LE1RF_---1LD_1RE1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_122_08 : ~halts (TM_from_str "1RB1LA_1LC0RG_1RD1LC_1RA0LE_---1LF_0LC1LE_1RD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LG_1LD1RC_1LA0RE_---1RF_0RC1RE_1LD1LG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_122_09 : ~halts (TM_from_str "1RB1LA_1LC0RG_1RE0LD_1RC0LA_0RF0LE_1LG---_1RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LG_1LE0RD_1LC0RA_0LF0RE_1RG---_1LA1LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_122_10 : ~halts (TM_from_str "1RB1LA_1LC0RG_1RE0LD_1RC0LA_1RF0LE_1LA---_1RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LG_1LE0RD_1LC0RA_1LF0RE_1RA---_1LA1LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_122_11 : ~halts (TM_from_str "1RB1LA_1LC1RE_0LA0LD_1LE0LB_0RF---_0LA0RG_1RF0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC1LE_0RA0RD_1RE0RB_0LF---_0RA0LG_1LF0LD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_122_12 : ~halts (TM_from_str "1RB1LA_1LC1RE_0LE1LD_1LE1LC_0RF1LG_0RA1RF_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC1LE_0RE1RD_1RE1RC_0LF1RG_0LA1LF_---0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_122_13 : ~halts (TM_from_str "1RB1LA_1LC1RE_1LA1LD_0RB0LG_0RF1RF_1RD1RB_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC1LE_1RA1RD_0LB0RG_0LF1LF_1LD1LB_---0RA") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_122_14 : ~halts (TM_from_str "1RB1LA_1RC0LB_1LD1RE_1RF0LA_0RD0RA_1LD0RG_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0RB_1RD1LE_1LF0RA_0LD0LA_1RD0LG_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_122_15 : ~halts (TM_from_str "1RB1LA_1RC0LB_1LD1RE_1RF0LA_0RD0RA_1LD1RG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0RB_1RD1LE_1LF0RA_0LD0LA_1RD1LG_0RE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_122_16 : ~halts (TM_from_str "1RB1LA_1RC0LB_1LD1RE_1RF0LA_0RD0RA_1LD1RG_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0RB_1RD1LE_1LF0RA_0LD0LA_1RD1LG_1LB---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_122_17 : ~halts (TM_from_str "1RB1LA_1RC0LB_1LD1RE_1RF0LA_0RD0RA_1LD1RG_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0RB_1RD1LE_1LF0RA_0LD0LA_1RD1LG_1LD---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_122_18 : ~halts (TM_from_str "1RB1LA_1RC0LD_0LA1LD_1RE1LC_1RA0RF_0LE1RG_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0RD_0RA1RD_1LE1RC_1LA0LF_0RE1LG_---1LF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_122_19 : ~halts (TM_from_str "1RB1LA_1RC0LD_0LD0RE_---1RE_1LF0RG_1LG0LA_1RD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0RD_0RD0LE_---1LE_1RF0LG_1RG0RA_1LD1RG") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_122_20 : ~halts (TM_from_str "1RB1LA_1RC0LE_1LD0RF_1RE1LD_---1RF_1LG0RD_1RD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0RE_1RD0LF_1LE1RD_---1LF_1RG0LD_1LD0RA") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_122_21 : ~halts (TM_from_str "1RB1LA_1RC0LE_1RD1LC_1LA0RF_0LA1LE_1RB1RG_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0RE_1LD1RC_1RA0LF_0RA1RE_1LB1LG_---1LF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_122_22 : ~halts (TM_from_str "1RB1LA_1RC0LE_1RD1LC_1RE0RF_0LA1LE_1RB1RG_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0RE_1LD1RC_1LE0LF_0RA1RE_1LB1LG_---1LF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_122_23 : ~halts (TM_from_str "1RB1LA_1RC0LF_1LD0RD_1LG0RE_1RF1LE_---1RD_1LE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0RF_1RD0LD_1RG0LE_1LF1RE_---1LD_1RE0RA") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_122_24 : ~halts (TM_from_str "1RB1LA_1RC0LF_1LD0RD_1LG0RE_1RF1LE_---1RD_1RE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0RF_1RD0LD_1RG0LE_1LF1RE_---1LD_1LE0RA") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
