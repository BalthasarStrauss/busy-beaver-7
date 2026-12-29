(* CTL7D_6550.v — 24 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6550) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6550_00 : ~halts (TM_from_str "1RB1RA_1LC0RF_0RA1LD_1RE0LG_0LC1LE_0RA0LC_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LF_0LA1RD_1LE0RG_0RC1RE_0LA0RC_---0LD") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6550_01 : ~halts (TM_from_str "1RB1RA_1LC0RF_1LG1LD_1LE0LF_1RB0RA_0LB1RE_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LF_1RG1RD_1RE0RF_1LB0LA_0RB1LE_---0RE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6550_02 : ~halts (TM_from_str "1RB1RB_1LC0RC_1LE1RD_0RG0RB_1LF0LC_0RA1LB_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC0LC_1RE1LD_0LG0LB_1RF0RC_0LA1RB_---1LD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6550_03 : ~halts (TM_from_str "1RB1RC_0LA1RE_1LA1LD_0RD0LC_1RF---_0RB0RG_0LE0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RA1LE_1RA1RD_0LD0RC_1LF---_0LB0LG_0RE0LF") (CPS_LRU_FAR 20000 10000 2 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6550_04 : ~halts (TM_from_str "1RB1RC_1LC0LE_1RA1LD_1RE1LF_---0LF_0LB1RG_0RC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0RE_1LA1RD_1LE1RF_---0RF_0RB1LG_0LC0RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6550_05 : ~halts (TM_from_str "1RB1RC_1LC1LA_0LG0RD_1LF0LE_1LD1LB_1RA0RE_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1RA_0RG0LD_1RF0RE_1RD1RB_1LA0LE_---0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6550_06 : ~halts (TM_from_str "1RB1RC_1LC1RE_1RD0LB_1RF1LE_0LG0RA_0RE---_0RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1LE_1LD0RB_1LF1RE_0RG0LA_0LE---_0LA0RC") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6550_07 : ~halts (TM_from_str "1RB1RD_0RC0RF_1LD1RD_0LE0RC_1RA0LD_1RG---_0LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC0LF_1RD1LD_0RE0LC_1LA0RD_1LG---_0RG1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6550_08 : ~halts (TM_from_str "1RB1RD_1LC0LD_0RA1LD_1LB1RE_0RG0RF_---0LE_0LC0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RD_0LA1RD_1RB1LE_0LG0LF_---0RE_0RC0LB") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6550_09 : ~halts (TM_from_str "1RB1RD_1RC0RA_1LD1RB_0RC1LE_---0LF_1LG0RF_1LB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0LA_1RD1LB_0LC1RE_---0RF_1RG0LF_1RB0RB") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6550_10 : ~halts (TM_from_str "1RB1RE_0LC1RC_0RD0LD_1RA0LE_1RF0RB_1LG---_0LD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC1LC_0LD0RD_1LA0RE_1LF0LB_1RG---_0RD1RG") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6550_11 : ~halts (TM_from_str "1RB1RE_1LC0RC_1RA0LD_1LB1LC_0RG0RF_1RA---_0LF1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LC_1LA0RD_1RB1RC_0LG0LF_1LA---_0RF1LC") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6550_12 : ~halts (TM_from_str "1RB1RE_1LC1LD_1RB0LB_0RC0RA_1RF---_1RG0RC_1LF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RD_1LB0RB_0LC0LA_1LF---_1LG0LC_1RF0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6550_13 : ~halts (TM_from_str "1RB1RE_1LC1RG_0LE0LD_1LC0LC_1RF1RF_0RG---_1RA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LG_0RE0RD_1RC0RC_1LF1LF_0LG---_1LA0LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6550_14 : ~halts (TM_from_str "1RB1RE_1RC0RF_1LD0RA_0LF1LA_0RC0RB_1RG0LG_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0LF_1RD0LA_0RF1RA_0LC0LB_1LG0RG_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6550_15 : ~halts (TM_from_str "1RB1RE_1RC1RG_1LD0RF_1RC0LE_1RB0LD_1RG---_0RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC1LG_1RD0LF_1LC0RE_1LB0RD_1LG---_0LA0LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6550_16 : ~halts (TM_from_str "1RB1RF_0LC0RA_1LD0RB_0LE0RE_1LA1LC_0RG1RD_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC0LA_1RD0LB_0RE0LE_1RA1RC_0LG1LD_---1RB") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6550_17 : ~halts (TM_from_str "1RB1RF_0RC0RD_1LA0LG_1RE1RB_1LF0RA_---0LC_1RB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0LD_1RA0RG_1LE1LB_1RF0LA_---0RC_1LB1RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6550_18 : ~halts (TM_from_str "1RB1RF_0RC1RA_1LD0LD_1LE1LC_1RF0RC_1LC0RG_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC1LA_1RD0RD_1RE1RC_1LF0LC_1RC0LG_1LB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6550_19 : ~halts (TM_from_str "1RB1RF_1RC0LD_1RD0RB_1LB1LE_0RF0RB_1RB1RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RD_1LD0LB_1RB1RE_0LF0LB_1LB1LG_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 3 3 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6550_20 : ~halts (TM_from_str "1RB1RF_1RC0RG_1LD1LE_1RC1LD_1RA0LF_0LE0RE_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0LG_1RD1RE_1LC1RD_1LA0RF_0RE0LE_---0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6550_21 : ~halts (TM_from_str "1RB1RF_1RC1LB_1RD0RA_1LE0LE_1RB0LD_0RA1RG_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1RB_1LD0LA_1RE0RE_1LB0RD_0LA1LG_1RD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6550_22 : ~halts (TM_from_str "1RB1RF_1RC1RF_0LD0LE_0RA1LC_0LD0RC_0RG---_1LC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1LF_0RD0RE_0LA1RC_0RD0LC_0LG---_1RC1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6550_23 : ~halts (TM_from_str "1RB1RF_1RC1RF_0LD0LE_0RA1LC_0LD0RE_0RG---_1LE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1LF_0RD0RE_0LA1RC_0RD0LE_0LG---_1RE1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
