(* CTL7D_2093.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2093) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2093_00 : ~halts (TM_from_str "1RB1RG_1LC1LC_1RE1LD_1LC0LB_---1RF_0RA1RE_1RF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RC_1LE1RD_1RC0RB_---1LF_0LA1LE_1LF0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2093_01 : ~halts (TM_from_str "1RB1RG_1LC1LD_0LE0LD_0LB1RE_0RF0RA_0RD0LB_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RD_0RE0RD_0RB1LE_0LF0LA_0LD0RB_---0RF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2093_02 : ~halts (TM_from_str "1RB1RG_1LC1LD_0LF0LD_0LE0LC_0RB0RF_1RE1RA_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RD_0RF0RD_0RE0RC_0LB0LF_1LE1LA_1LE---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2093_03 : ~halts (TM_from_str "1RB1RG_1LC1LD_1LA0LB_1LB1RE_1RF0RD_---1RA_0LC0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RD_1RA0RB_1RB1LE_1LF0LD_---1LA_0RC0LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2093_04 : ~halts (TM_from_str "1RB1RG_1LC1LD_1LA0LB_1LB1RE_1RF0RD_0LG1RA_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RD_1RA0RB_1RB1LE_1LF0LD_0RG1LA_---1RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2093_05 : ~halts (TM_from_str "1RB1RG_1LC1LD_1LD0LC_1LE0RC_0RF0LC_1RD1RA_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RD_1RD0RC_1RE0LC_0LF0RC_1LD1LA_0LE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2093_06 : ~halts (TM_from_str "1RB1RG_1LC1LD_1LG1RB_---0LE_1LF1RE_1LB0LF_1RA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RD_1RG1LB_---0RE_1RF1LE_1RB0RF_1LA0LG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2093_07 : ~halts (TM_from_str "1RB1RG_1LC1LD_1RD1RC_1LE1LB_---0LF_1LG0LF_0RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RD_1LD1LC_1RE1RB_---0RF_1RG0RF_0LA0RF") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2093_08 : ~halts (TM_from_str "1RB1RG_1LC1LD_1RE0LD_0LB1LC_1RF0RC_1RB0RA_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RD_1LE0RD_0RB1RC_1LF0LC_1LB0LA_0LB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2093_09 : ~halts (TM_from_str "1RB1RG_1LC1LD_1RE0LD_0RA0LB_0RF1RC_1RD1RC_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RD_1LE0RD_0LA0RB_0LF1LC_1LD1LC_0LB---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2093_10 : ~halts (TM_from_str "1RB1RG_1LC1LD_1RE0LD_1RC0LF_0RA1RA_1LE1LD_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RD_1LE0RD_1LC0RF_0LA1LA_1RE1RD_1LC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2093_11 : ~halts (TM_from_str "1RB1RG_1LC1LD_1RE0LD_1RC0LF_0RA1RA_1RG1LD_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RD_1LE0RD_1LC0RF_0LA1LA_1LG1RD_1LC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2093_12 : ~halts (TM_from_str "1RB1RG_1LC1LD_1RE0RB_0LB0RF_1RA1RF_0RA0LD_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RD_1LE0LB_0RB0LF_1LA1LF_0LA0RD_0LC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2093_13 : ~halts (TM_from_str "1RB1RG_1LC1LE_---0LD_1RA1RD_0LG0LF_0LC1LG_0RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RE_---0RD_1LA1LD_0RG0RF_0RC1RG_0LA0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2093_14 : ~halts (TM_from_str "1RB1RG_1LC1LE_0LE0LD_1LE0LC_1RF0RD_1RA0RE_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RE_0RE0RD_1RE0RC_1LF0LD_1LA0LE_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_2093_15 : ~halts (TM_from_str "1RB1RG_1LC1LE_0LE0LD_1RC0RE_1RF0LB_0RA1LD_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RE_0RE0RD_1LC0LE_1LF0RB_0LA1RD_0LF---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2093_16 : ~halts (TM_from_str "1RB1RG_1LC1LE_0RA1LD_1RB1LB_---1LF_1LC0LF_1RG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RE_0LA1RD_1LB1RB_---1RF_1RC0RF_1LG0LA") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2093_17 : ~halts (TM_from_str "1RB1RG_1LC1LE_0RD0LB_1LA1RC_0LC1RF_---0RA_1RD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RE_0LD0RB_1RA1LC_0RC1LF_---0LA_1LD0LE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2093_18 : ~halts (TM_from_str "1RB1RG_1LC1LE_0RD0LB_1LA1RC_0LC1RF_0LA0RA_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RE_0LD0RB_1RA1LC_0RC1LF_0RA0LA_0LF---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2093_19 : ~halts (TM_from_str "1RB1RG_1LC1LE_0RD0LB_1LA1RC_0LC1RF_0RB0RA_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RE_0LD0RB_1RA1LC_0RC1LF_0LB0LA_0LF---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2093_20 : ~halts (TM_from_str "1RB1RG_1LC1LE_0RD0LB_1LA1RC_0LC1RF_0RC0RA_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RE_0LD0RB_1RA1LC_0RC1LF_0LC0LA_0LF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2093_21 : ~halts (TM_from_str "1RB1RG_1LC1LE_0RD0LB_1LA1RC_0LC1RF_0RD0RA_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RE_0LD0RB_1RA1LC_0RC1LF_0LD0LA_0LF---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2093_22 : ~halts (TM_from_str "1RB1RG_1LC1LE_0RD0LB_1LA1RC_0LC1RF_0RE0RA_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RE_0LD0RB_1RA1LC_0RC1LF_0LE0LA_0LF---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2093_23 : ~halts (TM_from_str "1RB1RG_1LC1LE_0RD0LB_1LA1RC_0LC1RF_1RB0RA_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RE_0LD0RB_1RA1LC_0RC1LF_1LB0LA_0LF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2093_24 : ~halts (TM_from_str "1RB1RG_1LC1LE_0RD0LB_1RA1RC_1LF0LB_0RC0LE_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RE_0LD0RB_1LA1LC_1RF0RB_0LC0RE_1LD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
