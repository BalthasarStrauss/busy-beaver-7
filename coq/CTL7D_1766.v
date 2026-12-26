(* CTL7D_1766.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1766) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1766_00 : ~halts (TM_from_str "1RB1LC_0RC0RD_1LA0RF_1LE1RB_0LE1LC_0RG0LC_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC0LD_1RA0LF_1RE1LB_0RE1RC_0LG0RC_---0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1766_01 : ~halts (TM_from_str "1RB1LC_0RC0RE_1RD0LE_1LE0RA_0LF1LA_1RD0LG_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC0LE_1LD0RE_1RE0LA_0RF1RA_1LD0RG_---0LD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1766_02 : ~halts (TM_from_str "1RB1LC_0RC0RF_1RD0LF_1RE0RA_0LF---_1LC0RG_1LE1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC0LF_1LD0RF_1LE0LA_0RF---_1RC0LG_1RE1RB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1766_03 : ~halts (TM_from_str "1RB1LC_0RC1LA_1RD1RB_0RE1LF_1LA1RD_---0LG_1RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC1RA_1LD1LB_0LE1RF_1RA1LD_---0RG_1LD0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1766_04 : ~halts (TM_from_str "1RB1LC_0RC1RB_1LD1RC_1LA1LE_---1LF_0LG0LD_1LC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC1LB_1RD1LC_1RA1RE_---1RF_0RG0RD_1RC1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1766_05 : ~halts (TM_from_str "1RB1LC_0RC1RD_1LA0RA_0LE1RE_1RC0LF_---1LG_1RD1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC1LD_1RA0LA_0RE1LE_1LC0RF_---1RG_1LD1RD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1766_06 : ~halts (TM_from_str "1RB1LC_0RC1RE_1RD1LE_0LC0RG_1RF0LC_1RB0LA_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC1LE_1LD1RE_0RC0LG_1LF0RC_1LB0RA_0LF---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1766_07 : ~halts (TM_from_str "1RB1LC_1LA0LD_1LA0LA_---1RE_1RF1RB_1RB0RG_1RD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0RD_1RA0RA_---1LE_1LF1LB_1LB0LG_1LD1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1766_08 : ~halts (TM_from_str "1RB1LC_1LA0RD_1LA0LA_0LF0RE_1RG0LF_1RA1LE_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LD_1RA0RA_0RF0LE_1LG0RF_1LA1RE_---0LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1766_09 : ~halts (TM_from_str "1RB1LC_1LA0RD_1LA1LF_1RB0RE_1LE0LB_0LC1LG_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LD_1RA1RF_1LB0LE_1RE0RB_0RC1RG_1RD---") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1766_10 : ~halts (TM_from_str "1RB1LC_1LA0RD_1RD0LA_0RG0LE_0RC0LF_0RG0LC_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LD_1LD0RA_0LG0RE_0LC0RF_0LG0RC_1LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1766_11 : ~halts (TM_from_str "1RB1LC_1LA0RF_1LD---_1LE0LG_1RB0LD_1RG1RD_1LA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LF_1RD---_1RE0RG_1LB0RD_1LG1LD_1RA0LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_1766_12 : ~halts (TM_from_str "1RB1LC_1LA0RG_0LD0RA_1RE1LD_1RF1LA_---0RE_1LG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LG_0RD0LA_1LE1RD_1LF1RA_---0LE_1RG0LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1766_13 : ~halts (TM_from_str "1RB1LC_1LA0RG_1RD0LA_0RE0LD_1RF---_1RB1RB_1RD1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LG_1LD0RA_0LE0RD_1LF---_1LB1LB_1LD1RF") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1766_14 : ~halts (TM_from_str "1RB1LC_1LA1RD_1LA0LA_0RF0RE_1LA1RB_0LG0RG_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LD_1RA0RA_0LF0LE_1RA1LB_0RG0LG_1LE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1766_15 : ~halts (TM_from_str "1RB1LC_1LA1RD_1RB0LA_0RF0RE_1LB1RB_---0RG_1LG1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LD_1LB0RA_0LF0LE_1RB1LB_---0LG_1RG1RE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1766_16 : ~halts (TM_from_str "1RB1LC_1LB1LC_1RD1LF_1RA1RE_0RG0RC_1RD0LA_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RB1RC_1LD1RF_1LA1LE_0LG0LC_1LD0RA_---1RB") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1766_17 : ~halts (TM_from_str "1RB1LC_1LC0RF_0LG1LD_1LE0LA_1LA1RE_---1RB_1RG1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LF_0RG1RD_1RE0RA_1RA1LE_---1LB_1LG1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1766_18 : ~halts (TM_from_str "1RB1LC_1LC0RF_1RG0LD_0LE0LE_1LA1LD_1RC---_1RG1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LF_1LG0RD_0RE0RE_1RA1RD_1LC---_1LG1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1766_19 : ~halts (TM_from_str "1RB1LC_1LC1LB_0LD1LA_1RE0LE_0RF1LG_0LA1RE_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1RB_0RD1RA_1LE0RE_0LF1RG_0RA1LE_---0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1766_20 : ~halts (TM_from_str "1RB1LC_1LC1LB_0RE1LD_1LA0LD_0RA1RF_---1RG_0LD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1RB_0LE1RD_1RA0RD_0LA1LF_---1LG_0RD0LE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1766_21 : ~halts (TM_from_str "1RB1LC_1LC1LD_1LD0LB_1RE1RA_---0RF_1RG0RD_0RB0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1RD_1RD0RB_1LE1LA_---0LF_1LG0LD_0LB0LB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1766_22 : ~halts (TM_from_str "1RB1LC_1LC1LG_1RE0LD_0RB0LA_---0RF_1RE1RA_0LB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1RG_1LE0RD_0LB0RA_---0LF_1LE1LA_0RB1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1766_23 : ~halts (TM_from_str "1RB1LC_1LC1RE_1LD1RC_1RA1LB_0RG1LF_1LD0LD_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1LE_1RD1LC_1LA1RB_0LG1RF_1RD0RD_---0LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1766_24 : ~halts (TM_from_str "1RB1LC_1RC0RG_1LD1RD_1RE0LA_0RG0RF_---0LC_1RA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0LG_1RD1LD_1LE0RA_0LG0LF_---0RC_1LA0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
