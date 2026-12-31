(* CTL7D_6983.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6983) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6983_00 : ~halts (TM_from_str "1RB---_0RC0LE_1RD0LF_1LB0RG_1LB0RA_1LC1LA_1RC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RE_1LD0RF_1RB0LG_1RB0LA_1RC1RA_1LC1LB") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6983_01 : ~halts (TM_from_str "1RB---_0RC0RF_1LD1RG_0LE0LD_1RA0RC_1LE1RF_1RC1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LF_1RD1LG_0RE0RD_1LA0LC_1RE1LF_1LC1LC") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6983_02 : ~halts (TM_from_str "1RB---_0RC1RF_1LD0LG_1LE0RB_0RF0LE_1LG0LD_1LA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LF_1RD0RG_1RE0LB_0LF0RE_1RG0RD_1RA0LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6983_03 : ~halts (TM_from_str "1RB---_1LC1RD_0LE1LA_1LD0RB_0LC1LF_1RG0LF_1LC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LD_0RE1RA_1RD0LB_0RC1RF_1LG0RF_1RC0LE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6983_04 : ~halts (TM_from_str "1RB---_1RC0LF_0RD0RB_1LE0LE_0LF1RB_1RG1LD_1RG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RF_0LD0LB_1RE0RE_0RF1LB_1LG1RD_1LG1LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6983_05 : ~halts (TM_from_str "1RB0LA_0RC0LC_1LD1LA_1LE1RG_1LG1LF_1RD---_1LC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC0RC_1RD1RA_1RE1LG_1RG1RF_1LD---_1RC0LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6983_06 : ~halts (TM_from_str "1RB0LA_1LB0LC_0LD1LA_1RE---_0RF1RG_0RE1LF_1LC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RB0RC_0RD1RA_1LE---_0LF1LG_0LE1RF_1RC0RB") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6983_07 : ~halts (TM_from_str "1RB0LA_1LC0LE_1RG1RD_---1RE_1LB0LF_0LC1LA_0RG1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RE_1LG1LD_---1LE_1RB0RF_0RC1RA_0LG1LE") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6983_08 : ~halts (TM_from_str "1RB0LA_1LC0LG_0RD1LD_0LE1RF_1LB0RD_1LE1RC_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RG_0LD1RD_0RE1LF_1RB0LD_1RE1LC_---1RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6983_09 : ~halts (TM_from_str "1RB0LA_1LC1RD_1RE0RB_1LD1RC_1RA1LF_1RE1LG_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1LD_1LE0LB_1RD1LC_1LA1RF_1LE1RG_---1RE") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6983_10 : ~halts (TM_from_str "1RB0LA_1RC1RB_1LC0RD_---0RE_0RF0LF_1LF0LG_1RA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LB_1RC0LD_---0LE_0LF0RF_1RF0RG_1LA0LG") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6983_11 : ~halts (TM_from_str "1RB0LA_1RC1RB_1RD0RE_1LE0LA_---0RF_0LG0RG_1LG1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LB_1LD0LE_1RE0RA_---0LF_0RG0LG_1RG1RA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6983_12 : ~halts (TM_from_str "1RB0LA_1RC1RD_0LB0RG_0RE0LA_0RF0LA_1LF1LD_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_0RB0LG_0LE0RA_0LF0RA_1RF1RD_---1LB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6983_13 : ~halts (TM_from_str "1RB0LB_1RC0LE_1RD0RG_1LB0RF_0LA1LA_0RF1RC_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RE_1LD0LG_1RB0LF_0RA1RA_0LF1LC_0RF---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6983_14 : ~halts (TM_from_str "1RB0LB_1RC1LC_1RD0LA_1RE1RG_1LA0RF_1RG---_0RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1RC_1LD0RA_1LE1LG_1RA0LF_1LG---_0LA1LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6983_15 : ~halts (TM_from_str "1RB0LC_1LA1RC_1RD0LD_1RB1RE_0RF1RG_0RA1RC_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LC_1LD0RD_1LB1LE_0LF1LG_0LA1LC_---0RB") (RWL_mod_FAR 20000 10000 2 3200 2 3 3 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6983_16 : ~halts (TM_from_str "1RB0LC_1LA1RE_1RD0LD_0RB1LG_0RF0RC_1LC---_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LE_1LD0RD_0LB1RG_0LF0LC_1RC---_0RA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6983_17 : ~halts (TM_from_str "1RB0LC_1LC0LD_0LA0LD_1RE1LA_0RE0RF_1RG---_1LD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0RD_0RA0RD_1LE1RA_0LE0LF_1LG---_1RD0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6983_18 : ~halts (TM_from_str "1RB0LD_0RC0RD_1LD1RG_1LA0LE_1RF1LF_0RA0RD_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LD_1RD1LG_1RA0RE_1LF1RF_0LA0LD_1RF---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6983_19 : ~halts (TM_from_str "1RB0LD_1LC0RA_0LA1RA_0LB1LE_1RC0LF_---1LG_1LC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LA_0RA1LA_0RB1RE_1LC0RF_---1RG_1RC0RC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6983_20 : ~halts (TM_from_str "1RB0LD_1RC---_1LA0RG_1LF1LE_1RD0RA_1RE0LA_1RE0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC---_1RA0LG_1RF1RE_1LD0LA_1LE0RA_1LE0LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6983_21 : ~halts (TM_from_str "1RB0LD_1RC0LA_1LD0RE_1LB1RD_1RF1LG_0RB1RE_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0RA_1RD0LE_1RB1LD_1LF1RG_0LB1LE_---1LB") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6983_22 : ~halts (TM_from_str "1RB0LD_1RC0RA_1LA0RF_1LE1LE_1LC0LF_0RB1LG_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LA_1RA0LF_1RE1RE_1RC0RF_0LB1RG_1RC---") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6983_23 : ~halts (TM_from_str "1RB0LE_0LC1LF_1RC1RD_1LA1RE_0LB1RF_0RC0RG_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC1RF_1LC1LD_1RA1LE_0RB1LF_0LC0LG_---1LA") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6983_24 : ~halts (TM_from_str "1RB0LE_0RC0RB_0RD0LA_1RE0LB_1LF0LG_1LA0LE_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LB_0LD0RA_1LE0RB_1RF0RG_1RA0RE_---1RB") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
