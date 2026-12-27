(* CTL7D_2511.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2511) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2511_00 : ~halts (TM_from_str "1RB1LF_1LC0RE_---0LD_0RE1RF_1LA1RE_0LC1LG_1RF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LE_---0RD_0LE1LF_1RA1LE_0RC1RG_1LF0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2511_01 : ~halts (TM_from_str "1RB1LF_1LC0RE_0RB1LD_1LE1LB_1RA0LG_1LC0RA_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LE_0LB1RD_1RE1RB_1LA0RG_1RC0LA_1RA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2511_02 : ~halts (TM_from_str "1RB1LF_1LC1LE_0LD1LC_1RA0LA_1LG0RF_0LE0RC_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1RE_0RD1RC_1LA0RA_1RG0LF_0RE0LC_0RB---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2511_03 : ~halts (TM_from_str "1RB1LF_1LC1RA_1LE0RD_1RC1LD_---1LF_1LB0LG_1LD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LA_1RE0LD_1LC1RD_---1RF_1RB0RG_1RD0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2511_04 : ~halts (TM_from_str "1RB1LF_1LC1RC_1RG1LD_0LE0RG_1RF---_1RA0LF_1LB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LC_1LG1RD_0RE0LG_1LF---_1LA0RF_1RB0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2511_05 : ~halts (TM_from_str "1RB1LF_1RC0LB_1RD0RD_1LE0RF_---1LA_1RG1LA_1RA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0RB_1LD0LD_1RE0LF_---1RA_1LG1RA_1LA0LA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2511_06 : ~halts (TM_from_str "1RB1LF_1RC0LF_1RD---_1RE0RG_1LA0RF_0RG0LB_0LC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0RF_1LD---_1LE0LG_1RA0LF_0LG0RB_0RC1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2511_07 : ~halts (TM_from_str "1RB1LF_1RC0RA_1RD0RF_1RE---_1LF1LG_0RG0LE_1LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LA_1LD0LF_1LE---_1RF1RG_0LG0RE_1RA0RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2511_08 : ~halts (TM_from_str "1RB1LF_1RC0RB_0LD1LC_0LA1LE_1RE0RA_0LB0LG_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LB_0RD1RC_0RA1RE_1LE0LA_0RB0RG_1RF---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2511_09 : ~halts (TM_from_str "1RB1LF_1RC0RB_1LD1RA_---0LE_1LA0LE_0LG0LF_1RG0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LB_1RD1LA_---0RE_1RA0RE_0RG0RF_1LG0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2511_10 : ~halts (TM_from_str "1RB1LF_1RC1LB_1RD0RB_1LE1LD_1LB0LA_0LG0LE_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1RB_1LD0LB_1RE1RD_1RB0RA_0RG0RE_---0RC") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2511_11 : ~halts (TM_from_str "1RB1LF_1RC1RA_1RD0LE_1LE0RB_1LA1LC_---0LG_0LC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LA_1LD0RE_1RE0LB_1RA1RC_---0RG_0RC1RG") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2511_12 : ~halts (TM_from_str "1RB1LF_1RC1RB_1RD0RG_1RE0LD_1LA0LF_1LD0RA_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LB_1LD0LG_1LE0RD_1RA0RF_1RD0LA_---1RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2511_13 : ~halts (TM_from_str "1RB1LF_1RC1RC_1LD1RA_---1LE_1LA0LB_0LG0RB_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LC_1RD1LA_---1RE_1RA0RB_0RG0LB_---1RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2511_14 : ~halts (TM_from_str "1RB1LF_1RC1RF_1LD0LG_1LE1LD_1RA0LE_1LB0RE_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LF_1RD0RG_1RE1RD_1LA0RE_1RB0LE_---0RC") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2511_15 : ~halts (TM_from_str "1RB1LG_0LC---_1LD0LD_1RE0LC_0RF0RG_1LC0RA_1RE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC---_1RD0RD_1LE0RC_0LF0LG_1RC0LA_1LE0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2511_16 : ~halts (TM_from_str "1RB1LG_0LC0LD_---1LD_1RE0LE_1RF1LB_1LA0LG_0RC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC0RD_---1RD_1LE0RE_1LF1RB_1RA0RG_0LC0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2511_17 : ~halts (TM_from_str "1RB1LG_0LC0LF_0RE1LD_1LC0LA_1LB1RE_1RD1RC_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC0RF_0LE1RD_1RC0RA_1RB1LE_1LD1LC_---0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2511_18 : ~halts (TM_from_str "1RB1LG_0LC0RE_---1LD_1LA0LB_0LG1RF_1RD0RE_1RF1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC0LE_---1RD_1RA0RB_0RG1LF_1LD0LE_1LF1RD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2511_19 : ~halts (TM_from_str "1RB1LG_0LC1LD_1RF1LD_0LE1LB_1LB0LG_0RF0RA_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC1RD_1LF1RD_0RE1RB_1RB0RG_0LF0LA_0RF---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2511_20 : ~halts (TM_from_str "1RB1LG_0RC0LD_1LA0LG_1RC1LE_---0LF_1RD0LD_1RD0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0RD_1RA0RG_1LC1RE_---0RF_1LD0RD_1LD0LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2511_21 : ~halts (TM_from_str "1RB1LG_0RC0LD_1LA0RF_1LA1LE_---0LA_1RD1LF_1RF1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0RD_1RA0LF_1RA1RE_---0RA_1LD1RF_1LF1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2511_22 : ~halts (TM_from_str "1RB1LG_0RC0LE_0RD1LC_1LE0LA_1LF0LG_1RA1LF_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0RE_0LD1RC_1RE0RA_1RF0RG_1LA1RF_---1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_2511_23 : ~halts (TM_from_str "1RB1LG_0RC0LE_1RD0LD_1LE1RG_0RA0LF_1LC0LF_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0RE_1LD0RD_1RE1LG_0LA0RF_1RC0RF_0LB---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2511_24 : ~halts (TM_from_str "1RB1LG_0RC0RB_1LD0RA_0LE---_1LF1LD_1RA0LC_0LE0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0LB_1RD0LA_0RE---_1RF1RD_1LA0RC_0RE0RF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
