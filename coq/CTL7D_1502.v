(* CTL7D_1502.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1502) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_1502_00 : ~halts (TM_from_str "1RB0LB_0RC0RF_1LD0RF_1LE0LG_1LA0LC_1RB1RE_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC0LF_1RD0LF_1RE0RG_1RA0RC_1LB1LE_0RD---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1502_01 : ~halts (TM_from_str "1RB0LB_0RC1LC_1LD0RF_1RE---_0LA1LF_0RG1LE_1LC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1RC_1RD0LF_1LE---_0RA1RF_0LG1RE_1RC0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1502_02 : ~halts (TM_from_str "1RB0LB_0RC1LC_1RD0LA_1LE0RF_1LB0LD_1LD1RG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1RC_1LD0RA_1RE0LF_1RB0RD_1RD1LG_---0LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1502_03 : ~halts (TM_from_str "1RB0LB_0RC1LF_1RD1RG_0RE0RF_1LF---_1LC1RC_1LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1RF_1LD1LG_0LE0LF_1RF---_1RC1LC_1RA0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1502_04 : ~halts (TM_from_str "1RB0LB_0RC1RF_0LD0LA_1RE0LG_1RF---_0RG0RD_1LG1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1LF_0RD0RA_1LE0RG_1LF---_0LG0LD_1RG1RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1502_05 : ~halts (TM_from_str "1RB0LB_1LA0LC_1LC1LD_1LE---_0RF0LE_1LA1RG_0RB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RA0RC_1RC1RD_1RE---_0LF0RE_1RA1LG_0LB0LG") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1502_06 : ~halts (TM_from_str "1RB0LB_1LA1LC_1LG0RD_1RF1RE_0RC---_0RA1RF_0LB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RA1RC_1RG0LD_1LF1LE_0LC---_0LA1LF_0RB1LA") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1502_07 : ~halts (TM_from_str "1RB0LB_1LC0LB_1LD1LC_1RE---_1LA1RF_1RG0RG_1RE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0RB_1RD1RC_1LE---_1RA1LF_1LG0LG_1LE1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1502_08 : ~halts (TM_from_str "1RB0LB_1LC0LG_1LE1LD_0LE0LB_1RE1RF_0RA0RC_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0RG_1RE1RD_0RE0RB_1LE1LF_0LA0LC_---0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1502_09 : ~halts (TM_from_str "1RB0LB_1LC0RD_0LG0LD_1RA1LE_0LF---_1LC1LA_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LD_0RG0RD_1LA1RE_0RF---_1RC1RA_0LA1LG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1502_10 : ~halts (TM_from_str "1RB0LB_1LC0RE_1RD0LD_1LA0RF_1RF---_0RC0LG_1LF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LE_1LD0RD_1RA0LF_1LF---_0LC0RG_1RF1LA") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1502_11 : ~halts (TM_from_str "1RB0LB_1LC1LB_0RE1LD_1LA1RF_---1RF_1RE0RG_0LA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1RB_0LE1RD_1RA1LF_---1LF_1LE0LG_0RA1LD") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1502_12 : ~halts (TM_from_str "1RB0LB_1LC1LF_1LA1LD_0LE---_1RD0RF_1LB1RG_0RE0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1RF_1RA1RD_0RE---_1LD0LF_1RB1LG_0LE0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1502_13 : ~halts (TM_from_str "1RB0LB_1LC1LG_1LD0LC_0RE1LB_---1RF_1RA0RE_1LB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1RG_1RD0RC_0LE1RB_---1LF_1LA0LE_1RB1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1502_14 : ~halts (TM_from_str "1RB0LB_1LC1LG_1LD1LB_1RE1LE_0LA1RF_---0RG_0RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1RG_1RD1RB_1LE1RE_0RA1LF_---0LG_0LA1LD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1502_15 : ~halts (TM_from_str "1RB0LB_1LC1RF_1LD0LC_1LE0LC_1RA1LE_0RE1RG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LF_1RD0RC_1RE0RC_1LA1RE_0LE1LG_0LC---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1502_16 : ~halts (TM_from_str "1RB0LB_1LC1RG_1RE1LD_0RA0LC_0RA1RF_0RD---_1RF1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LG_1LE1RD_0LA0RC_0LA1LF_0LD---_1LF1LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1502_17 : ~halts (TM_from_str "1RB0LB_1RC0LA_0RD0RF_0LE1RG_1RF1LE_1LD1RB_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RA_0LD0LF_0RE1LG_1LF1RE_1RD1LB_---0LF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1502_18 : ~halts (TM_from_str "1RB0LB_1RC0LA_1RD0LC_0RE1RG_1LE1RF_1RC1LA_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RA_1LD0RC_0LE1LG_1RE1LF_1LC1RA_---0LF") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1502_19 : ~halts (TM_from_str "1RB0LB_1RC0RC_1LD1RF_1LA0LE_0RE0LF_0RC0LG_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0LC_1RD1LF_1RA0RE_0LE0RF_0LC0RG_---1LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1502_20 : ~halts (TM_from_str "1RB0LB_1RC0RG_1LD1LC_0LG0LE_---1LF_0RF0LD_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0LG_1RD1RC_0RG0RE_---1RF_0LF0RD_1LA0RG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1502_21 : ~halts (TM_from_str "1RB0LB_1RC1LA_1RD1LF_1RE0RA_1LE1LC_1RA0LG_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1RA_1LD1RF_1LE0LA_1RE1RC_1LA0RG_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1502_22 : ~halts (TM_from_str "1RB0LB_1RC1LB_1RD0RE_1LD0RB_1LF1RG_0LG---_1RF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1RB_1LD0LE_1RD0LB_1RF1LG_0RG---_1LF0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1502_23 : ~halts (TM_from_str "1RB0LB_1RC1LD_1RD1LF_1LB1RE_0RA1LA_0RG1RF_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1RD_1LD1RF_1RB1LE_0LA1RA_0LG1LF_---1LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1502_24 : ~halts (TM_from_str "1RB0LB_1RC1LF_1LD1RA_---0LE_1LG1LA_1RD0RC_0RB1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1RF_1RD1LA_---0RE_1RG1RA_1LD0LC_0LB1RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
