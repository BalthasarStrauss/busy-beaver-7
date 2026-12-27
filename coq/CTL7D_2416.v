(* CTL7D_2416.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2416) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2416_00 : ~halts (TM_from_str "1RB1LC_1LA0RE_1RD0LA_0LD1LE_1RB1RF_---0RG_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LE_1LD0RA_0RD1RE_1LB1LF_---0LG_1LA0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2416_01 : ~halts (TM_from_str "1RB1LC_1LA0RE_1RD0LA_0RG0LB_0LF1RD_1RA0LB_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LE_1LD0RA_0LG0RB_0RF1LD_1LA0RB_---0LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2416_02 : ~halts (TM_from_str "1RB1LC_1LA0RF_1LD1LG_0RE---_1LA0LE_1LA1RF_0LE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LF_1RD1RG_0LE---_1RA0RE_1RA1LF_0RE0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2416_03 : ~halts (TM_from_str "1RB1LC_1LA0RG_1LD1LE_1RA0RA_1LF0LA_1RG---_0RC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LG_1RD1RE_1LA0LA_1RF0RA_1LG---_0LC0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2416_04 : ~halts (TM_from_str "1RB1LC_1LA0RG_1RA1LD_0RE0LA_1RF0LF_1RA---_0RC1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LG_1LA1RD_0LE0RA_1LF0RF_1LA---_0LC1LD") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2416_05 : ~halts (TM_from_str "1RB1LC_1LA1LB_1RD1LF_1RA1RE_0RG0RC_0RA0LA_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RB_1LD1RF_1LA1LE_0LG0LC_0LA0RA_---1LB") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2416_06 : ~halts (TM_from_str "1RB1LC_1LA1LG_1RD1LF_1RA1RE_0RG0RC_0RA0LA_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RG_1LD1RF_1LA1LE_0LG0LC_0LA0RA_---1RA") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2416_07 : ~halts (TM_from_str "1RB1LC_1LA1RD_1LA0LG_0RF1RE_---1RD_1RG0RC_1LA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LD_1RA0RG_0LF1LE_---1LD_1LG0LC_1RA1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_2416_08 : ~halts (TM_from_str "1RB1LC_1LA1RD_1LB1LF_1RB0RE_1RA0RB_0LA1LG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LD_1RB1RF_1LB0LE_1LA0LB_0RA1RG_0RC---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2416_09 : ~halts (TM_from_str "1RB1LC_1LC---_1LE0LD_1LC0RF_0LF1RF_1RG1LA_1RE1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC---_1RE0RD_1RC0LF_0RF1LF_1LG1RA_1LE1LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2416_10 : ~halts (TM_from_str "1RB1LC_1LC0RD_0LE1LA_1RB1RA_1RD0LF_1RB1LG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LD_0RE1RA_1LB1LA_1LD0RF_1LB1RG_---0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2416_11 : ~halts (TM_from_str "1RB1LC_1RC0LF_1LD1LE_1LA1RD_1LF0LA_---1RG_0RD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0RF_1RD1RE_1RA1LD_1RF0RA_---1LG_0LD0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2416_12 : ~halts (TM_from_str "1RB1LC_1RC0RA_1RD1RF_0LE0RG_0LE1LA_1LD0RF_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0LA_1LD1LF_0RE0LG_0RE1RA_1RD0LF_---1RE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2416_13 : ~halts (TM_from_str "1RB1LC_1RC0RB_1RD0LC_1RE0LD_1RF0RG_1LA0RA_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0LB_1LD0RC_1LE0RD_1LF0LG_1RA0LA_---0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2416_14 : ~halts (TM_from_str "1RB1LD_0LC0LG_1LA1RC_1LE1LB_0LF0LE_1RF0RC_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC0RG_1RA1LC_1RE1RB_0RF0RE_1LF0LC_---1RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2416_15 : ~halts (TM_from_str "1RB1LD_0LC0RE_---0LD_1RE1LF_1RF1RG_1LA0LC_0RF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC0LE_---0RD_1LE1RF_1LF1LG_1RA0RC_0LF0LA") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2416_16 : ~halts (TM_from_str "1RB1LD_0RC0LB_1RD0LG_1RE1LF_1LD0RA_0LC0LD_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0RB_1LD0RG_1LE1RF_1RD0LA_0RC0RD_---0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2416_17 : ~halts (TM_from_str "1RB1LD_0RC0LD_1RD0LA_1LE0RB_1LF0LD_0LA0LG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0RD_1LD0RA_1RE0LB_1RF0RD_0RA0RG_0RE---") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2416_18 : ~halts (TM_from_str "1RB1LD_0RC1RF_1LC0RD_1RF0LE_1LF0LG_0LA1RB_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LF_1RC0LD_1LF0RE_1RF0RG_0RA1LB_1LC---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2416_19 : ~halts (TM_from_str "1RB1LD_1LC0LA_0RE0LD_1LB0LF_0RF1RE_0RG1RC_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0RA_0LE0RD_1RB0RF_0LF1LE_0LG1LC_0RA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2416_20 : ~halts (TM_from_str "1RB1LD_1LC0RE_1RA1LD_0LC0LA_1RF1LE_---0RG_1RA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LE_1LA1RD_0RC0RA_1LF1RE_---0LG_1LA0LC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2416_21 : ~halts (TM_from_str "1RB1LD_1LC1LB_1RD0RA_0LE1RF_0LC0LB_1RG0RD_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1RB_1LD0LA_0RE1LF_0RC0RB_1LG0LD_1LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2416_22 : ~halts (TM_from_str "1RB1LD_1LC1RE_---1LD_1LE0RE_0RF1LG_0LA1RB_0LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LE_---1RD_1RE0LE_0LF1RG_0RA1LB_0RA0RB") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2416_23 : ~halts (TM_from_str "1RB1LD_1LC1RF_1RB0RA_0LE0RF_1LA0LG_1RC1LE_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LF_1LB0LA_0RE0LF_1RA0RG_1LC1RE_---1RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2416_24 : ~halts (TM_from_str "1RB1LD_1RC0LB_0LD0RA_0LF1LE_1RF1LA_0LA1RG_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RB_0RD0LA_0RF1RE_1LF1RA_0RA1LG_0LB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
