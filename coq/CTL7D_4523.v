(* CTL7D_4523.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4523) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4523_00 : ~halts (TM_from_str "1RB0RA_0LC0LF_0RF1LD_1LE1LG_0LC---_1RA0LE_1RC1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0RF_0LF1RD_1RE1RG_0RC---_1LA0RE_1LC1RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4523_01 : ~halts (TM_from_str "1RB0RA_0RC1LA_1LD1RF_0LE1RG_0LF0LF_1RA1LD_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC1RA_1RD1LF_0RE1LG_0RF0RF_1LA1RD_---0LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4523_02 : ~halts (TM_from_str "1RB0RA_1LC1RA_0LD0LC_0RE1LF_0RB1LC_1LG0LF_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LA_0RD0RC_0LE1RF_0LB1RC_1RG0RF_0RE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4523_03 : ~halts (TM_from_str "1RB0RB_0LC1LF_1LC0LD_0LE1LD_1RF---_1RG0RF_1RB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0RC1RF_1RC0RD_0RE1RD_1LF---_1LG0LF_1LB0RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4523_04 : ~halts (TM_from_str "1RB0RC_1RC0LE_0LD1RG_0RE1RD_1LF0LA_0LG---_0RB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC0RE_0RD1LG_0LE1LD_1RF0RA_0RG---_0LB0RB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4523_05 : ~halts (TM_from_str "1RB0RD_0RC1RG_1LD0RF_1LE0LD_1LB0LD_0RF1RB_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC1LG_1RD0LF_1RE0RD_1RB0RD_0LF1LB_---1LA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4523_06 : ~halts (TM_from_str "1RB0RD_1LC0RG_1LD0LB_1RE0LF_0RA1RE_1LC1LC_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LG_1RD0RB_1LE0RF_0LA1LE_1RC1RC_1RB---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4523_07 : ~halts (TM_from_str "1RB0RD_1LC1LF_0RA1LB_0LA1RE_1LE1RA_0LB1RG_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1RF_0LA1RB_0RA1LE_1RE1LA_0RB1LG_---0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4523_08 : ~halts (TM_from_str "1RB0RE_0RC0RA_0LD0LB_1LE1LF_1RG1RD_1RC1LC_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0LA_0RD0RB_1RE1RF_1LG1LD_1LC1RC_---1LF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4523_09 : ~halts (TM_from_str "1RB0RE_1LC0LD_1RD0LB_0RA1RD_1LF1RG_0LF1LD_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RD_1LD0RB_0LA1LD_1RF1LG_0RF1RD_0LD---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4523_10 : ~halts (TM_from_str "1RB0RE_1LC1LE_1RD0LB_1LF1RA_1RF0RD_0LG0RD_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RE_1LD0RB_1RF1LA_1LF0LD_0RG0LD_---0RC") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4523_11 : ~halts (TM_from_str "1RB0RE_1RC0LE_0LD1RG_0RE1RD_1LF0LA_0LG---_0RB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0RE_0RD1LG_0LE1LD_1RF0RA_0RG---_0LB0RB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4523_12 : ~halts (TM_from_str "1RB0RF_1LC0LE_1RE1LD_0LB0LD_1RA0LF_1LC0RG_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RE_1LE1RD_0RB0RD_1LA0RF_1RC0LG_1LE---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4523_13 : ~halts (TM_from_str "1RB0RG_0RC0RA_0LD0LB_1LE1RB_1RF1LC_1RD0RF_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0LA_0RD0RB_1RE1LB_1LF1RC_1LD0LF_1RD---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4523_14 : ~halts (TM_from_str "1RB0RG_1LC1RA_1LA0LD_1RA0LE_0RF0LF_1RD1LC_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LA_1RA0RD_1LA0RE_0LF0RF_1LD1RC_0LC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4523_15 : ~halts (TM_from_str "1RB0RG_1LC1RA_1LA0LD_1RA0LE_0RF0LF_1RD1LC_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LA_1RA0RD_1LA0RE_0LF0RF_1LD1RC_1LD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4523_16 : ~halts (TM_from_str "1RB0RG_1RC1RC_1RD0RA_0LE0LG_1RF1LE_---0RG_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LC_1LD0LA_0RE0RG_1LF1RE_---0LG_1LA0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4523_17 : ~halts (TM_from_str "1RB1LA_0LA0RC_0RD0LD_1LE0RG_0LF1RC_1LC---_0LA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RA0LC_0LD0RD_1RE0LG_0RF1LC_1RC---_0RA0LE") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4523_18 : ~halts (TM_from_str "1RB1LA_1RC0LF_1LD1RE_1LB1LD_1RF0LA_0RG0RE_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0RF_1RD1LE_1RB1RD_1LF0RA_0LG0LE_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4523_19 : ~halts (TM_from_str "1RB1LB_1LC0RA_1LF0RD_1RE1LD_---1RC_0RD0LG_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0LA_1RF0LD_1LE1RD_---1LC_0LD0RG_0RA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4523_20 : ~halts (TM_from_str "1RB1LD_0LC1LB_0RD1LA_1LE0RF_0RF0LB_1RG1LF_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC1RB_0LD1RA_1RE0LF_0LF0RB_1LG1RF_---1LD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4523_21 : ~halts (TM_from_str "1RB1LD_1LC0LA_1LA0LC_1RE0LD_1RB0RF_1RG---_0LE1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0RA_1RA0RC_1LE0RD_1LB0LF_1LG---_0RE1LC") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4523_22 : ~halts (TM_from_str "1RB1LD_1LC0RA_---1LA_0LE1LG_1LF1LD_1RB1RF_1LB1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LA_---1RA_0RE1RG_1RF1RD_1LB1LF_1RB1RE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4523_23 : ~halts (TM_from_str "1RB1LD_1LC1RA_0RB0LC_---0LE_0LB0LF_1LC0LG_1RG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LA_0LB0RC_---0RE_0RB0RF_1RC0RG_1LG0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4523_24 : ~halts (TM_from_str "1RB1LE_1RC---_1LD0RD_1RG0LA_0LF1LA_1RG1LG_1LF1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC---_1RD0LD_1LG0RA_0RF1RA_1LG1RG_1RF1RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
