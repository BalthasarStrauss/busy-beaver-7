(* CTL7D_979.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 979) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_979_00 : ~halts (TM_from_str "1RB1LC_0LA1RD_1LA0LA_0RG1RE_0RF1LB_0LA1RD_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1LD_1RA0RA_0LG1LE_0LF1RB_0RA1LD_---1LC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_979_01 : ~halts (TM_from_str "1RB1LC_0LC0LB_1RD1LC_1RE0RE_0RF0LB_1RG---_1RA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RC0RB_1LD1RC_1LE0LE_0LF0RB_1LG---_1LA0LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_979_02 : ~halts (TM_from_str "1RB1LC_0LC0LD_0RB1LA_1RF1LE_1LC1LG_0RA1RG_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RC0RD_0LB1RA_1LF1RE_1RC1RG_0LA1LG_---0LF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_979_03 : ~halts (TM_from_str "1RB1LC_0LC1RG_1RF1RD_0RE0LD_0LC1RG_1LA0RC_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RC1LG_1LF1LD_0LE0RD_0RC1LG_1RA0LC_0LA---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_979_04 : ~halts (TM_from_str "1RB1LC_0RC1RA_0RD0RA_1LE1RG_1LF---_0LG0LE_0RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC1LA_0LD0LA_1RE1LG_1RF---_0RG0RE_0LA0RF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_979_05 : ~halts (TM_from_str "1RB1LC_0RC1RD_1LA0LA_1LA1RE_0RF1RG_---1RG_0LB1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC1LD_1RA0RA_1RA1LE_0LF1LG_---1LG_0RB1LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_979_06 : ~halts (TM_from_str "1RB1LC_1LA---_1LD0LA_0RE1LG_1LD1RF_1LA1RD_0LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA---_1RD0RA_0LE1RG_1RD1LF_1RA1LD_0RA0RF") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_979_07 : ~halts (TM_from_str "1RB1LC_1LA---_1LD0RD_0RE1LG_1RF0LD_1LA1RD_0LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA---_1RD0LD_0LE1RG_1LF0RD_1RA1LD_0RA0RF") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_979_08 : ~halts (TM_from_str "1RB1LC_1LA0RD_1LD1LE_0RC1LG_1RF0LF_1RF1RB_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LD_1RD1RE_0LC1RG_1LF0RF_1LF1LB_0RA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_979_09 : ~halts (TM_from_str "1RB1LC_1LA0RE_0LD0LG_1RA1LC_1LG1RF_1LD1RB_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LE_0RD0RG_1LA1RC_1RG1LF_1RD1LB_1RB---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_979_10 : ~halts (TM_from_str "1RB1LC_1LA0RF_0RD1RG_1LG0LE_1LA1LF_0RC---_0LD1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LF_0LD1LG_1RG0RE_1RA1RF_0LC---_0RD1RD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_979_11 : ~halts (TM_from_str "1RB1LC_1LA0RF_1RD---_1LF0RE_0LG1RD_1RB0LD_1RE1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LF_1LD---_1RF0LE_0RG1LD_1LB0RD_1LE1RB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_979_12 : ~halts (TM_from_str "1RB1LC_1LA0RF_1RD0LA_0LA0RE_1RA0LD_1RB0RG_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LF_1LD0RA_0RA0LE_1LA0RD_1LB0LG_---1RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_979_13 : ~halts (TM_from_str "1RB1LC_1LA1LD_0LB0LF_1RE1LD_1LF0RD_1LG0LA_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_0RB0RF_1LE1RD_1RF0LD_1RG0RA_---1RF") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_979_14 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LA1LF_---0RE_1RB1RE_0LC0LG_1LB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RA1RF_---0LE_1LB1LE_0RC0RG_1RB0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_979_15 : ~halts (TM_from_str "1RB1LC_1LA1RD_0LB0LG_0RE1RF_---0RF_0RA1RB_1LB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LD_0RB0RG_0LE1LF_---0LF_0LA1LB_1RB1RG") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_979_16 : ~halts (TM_from_str "1RB1LC_1LA1RD_1LA0LE_0RF0RE_1RG1LA_1LB0RC_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LD_1RA0RE_0LF0LE_1LG1RA_1RB0LC_0RE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_979_17 : ~halts (TM_from_str "1RB1LC_1LA1RD_1RB0LA_0RG0RE_1LB0LF_0RC1LE_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LD_1LB0RA_0LG0LE_1RB0RF_0LC1RE_---0LF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_979_18 : ~halts (TM_from_str "1RB1LC_1LA1RD_1RB0LA_1RE0RB_1RB0LF_1LE1LG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LD_1LB0RA_1LE0LB_1LB0RF_1RE1RG_---0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_979_19 : ~halts (TM_from_str "1RB1LC_1LA1RD_1RD0LA_1LE0RB_1LA0LF_0LG1RB_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LD_1LD0RA_1RE0LB_1RA0RF_0RG1LB_---0RE") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_979_20 : ~halts (TM_from_str "1RB1LC_1LA1RD_1RD0LA_1LE0RB_1LA0LF_0LG1RE_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LD_1LD0RA_1RE0LB_1RA0RF_0RG1LE_---0RE") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_979_21 : ~halts (TM_from_str "1RB1LC_1LA1RD_1RD0LA_1RG1LE_---0LF_1LA0LD_0LA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LD_1LD0RA_1LG1RE_---0RF_1RA0RD_0RA0LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_979_22 : ~halts (TM_from_str "1RB1LC_1LA1RD_1RD1LF_1RA1RE_0RG0RC_1RG0LA_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LD_1LD1RF_1LA1LE_0LG0LC_1LG0RA_---1RB") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_979_23 : ~halts (TM_from_str "1RB1LC_1LA1RD_1RD1LG_1RE0RB_0RF1RG_0LA---_1LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LD_1LD1RG_1LE0LB_0LF1LG_0RA---_1RA0RC") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_979_24 : ~halts (TM_from_str "1RB1LC_1LA1RD_1RD1LG_1RE0RB_1RF1RG_1LC---_1LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LD_1LD1RG_1LE0LB_1LF1LG_1RC---_1RA0RC") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
