(* CTL7D_1229.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1229) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_1229_00 : ~halts (TM_from_str "1RB1LF_1LC0LE_1RD1LC_1LE0RC_0RG1LF_0LB1LA_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0RE_1LD1RC_1RE0LC_0LG1RF_0RB1RA_1RD---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1229_01 : ~halts (TM_from_str "1RB1LF_1LC0RA_1RD1LC_0LA0RE_1RG1RD_0LA1LA_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LA_1LD1RC_0RA0LE_1LG1LD_0RA1RA_---0RF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1229_02 : ~halts (TM_from_str "1RB1LF_1LC0RC_1RA0LD_0LE1LF_0LB0RE_1LG1RB_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LC_1LA0RD_0RE1RF_0RB0LE_1RG1LB_---1RD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1229_03 : ~halts (TM_from_str "1RB1LF_1LC0RC_1RA0LD_0LE1LF_0LB1LC_1LG1RB_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LC_1LA0RD_0RE1RF_0RB1RC_1RG1LB_---1RD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1229_04 : ~halts (TM_from_str "1RB1LF_1LC0RC_1RA0LD_0LE1LF_1LC1LC_1LG1RB_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LC_1LA0RD_0RE1RF_1RC1RC_1RG1LB_---1RD") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1229_05 : ~halts (TM_from_str "1RB1LF_1LC0RC_1RB1RD_1RB1LE_1RA1LD_---0LG_1RD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LC_1LB1LD_1LB1RE_1LA1RD_---0RG_1LD0RA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1229_06 : ~halts (TM_from_str "1RB1LF_1LC0RC_1RD0LD_1RA0LE_1RB1LE_1LB1RG_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LC_1LD0RD_1LA0RE_1LB1RE_1RB1LG_---0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1229_07 : ~halts (TM_from_str "1RB1LF_1LC0RC_1RE1LD_0LB0LG_1LF0RA_1RG0LD_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LC_1LE1RD_0RB0RG_1RF0LA_1LG0RD_---1LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1229_08 : ~halts (TM_from_str "1RB1LF_1LC0RC_1RE1LD_0LB1LG_1LG0RA_1RF1RE_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LC_1LE1RD_0RB1RG_1RG0LA_1LF1LE_---0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1229_09 : ~halts (TM_from_str "1RB1LF_1LC0RC_1RE1RD_---1RC_1RF0LA_0LG1LA_1RE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LC_1LE1LD_---1LC_1LF0RA_0RG1RA_1LE1RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1229_10 : ~halts (TM_from_str "1RB1LF_1LC0RD_---0LD_1RE0LE_1RF1LC_1LG0LB_1RE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LD_---0RD_1LE0RE_1LF1RC_1RG0RB_1LE0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1229_11 : ~halts (TM_from_str "1RB1LF_1LC0RD_0LD1LC_0RE1LA_1RF0LC_0LG1LD_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LD_0RD1RC_0LE1RA_1LF0RC_0RG1RD_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1229_12 : ~halts (TM_from_str "1RB1LF_1LC0RD_0LD1LC_0RE1LA_1RF0LC_0LG1LD_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LD_0RD1RC_0LE1RA_1LF0RC_0RG1RD_---1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1229_13 : ~halts (TM_from_str "1RB1LF_1LC0RD_0LE1LA_0RF0RB_1RE1RB_---0LG_1LC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LD_0RE1RA_0LF0LB_1LE1LB_---0RG_1RC1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1229_14 : ~halts (TM_from_str "1RB1LF_1LC0RD_0LE1RB_1LC0RA_1LG0LF_0RB---_0LA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LD_0RE1LB_1RC0LA_1RG0RF_0LB---_0RA1RB") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1229_15 : ~halts (TM_from_str "1RB1LF_1LC0RD_0RB1RC_1LE1RB_0LF---_0LA0LG_1RF1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LD_0LB1LC_1RE1LB_0RF---_0RA0RG_1LF1RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1229_16 : ~halts (TM_from_str "1RB1LF_1LC0RD_0RF1LA_---0RE_1RA0RG_0LE0LF_1LG1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LD_0LF1RA_---0LE_1LA0LG_0RE0RF_1RG1LC") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1229_17 : ~halts (TM_from_str "1RB1LF_1LC0RD_0RF1LA_---1RE_0RB0RA_1RD0LG_1RB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LD_0LF1RA_---1LE_0LB0LA_1LD0RG_1LB0RA") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1229_18 : ~halts (TM_from_str "1RB1LF_1LC0RD_0RG1LA_---1RE_1RB0RA_1RD0LG_0RB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LD_0LG1RA_---1LE_1LB0LA_1LD0RG_0LB0RA") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1229_19 : ~halts (TM_from_str "1RB1LF_1LC0RD_1LA0LB_0LE0RE_1RB1LA_1LG---_0RE1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LD_1RA0RB_0RE0LE_1LB1RA_1RG---_0LE1RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1229_20 : ~halts (TM_from_str "1RB1LF_1LC0RD_1LA0LB_0LE0RE_1RB1LA_1LG---_1RB1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LD_1RA0RB_0RE0LE_1LB1RA_1RG---_1LB1RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1229_21 : ~halts (TM_from_str "1RB1LF_1LC0RD_1LA0LB_0LE0RE_1RB1LE_1LG---_1RB1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LD_1RA0RB_0RE0LE_1LB1RE_1RG---_1LB1RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1229_22 : ~halts (TM_from_str "1RB1LF_1LC0RD_1LA0LB_0RA0RE_0LD0LE_0LG---_0RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LD_1RA0RB_0LA0LE_0RD0RE_0RG---_0LA0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1229_23 : ~halts (TM_from_str "1RB1LF_1LC0RD_1LA0LB_0RA0RE_0LD0LF_0LG---_1RE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LD_1RA0RB_0LA0LE_0RD0RF_0RG---_1LE0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1229_24 : ~halts (TM_from_str "1RB1LF_1LC0RD_1LA0LB_0RA0RE_1RB0LA_0LG---_0RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LD_1RA0RB_0LA0LE_1LB0RA_0RG---_0LA0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
