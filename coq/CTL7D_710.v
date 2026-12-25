(* CTL7D_710.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 710) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_710_00 : ~halts (TM_from_str "1RB0RF_1LC0RG_1RE1LD_0LC0RF_0RA---_0LC0LF_0LE1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LG_1LE1RD_0RC0LF_0LA---_0RC0RF_0RE1LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_710_01 : ~halts (TM_from_str "1RB0RF_1LC0RG_1RE1LD_0LC0RF_0RA---_0LC0LF_1RB1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LG_1LE1RD_0RC0LF_0LA---_0RC0RF_1LB1LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_710_02 : ~halts (TM_from_str "1RB0RF_1LC0RG_1RE1LD_0LC1LA_1RA1LD_0RC1RC_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LG_1LE1RD_0RC1RA_1LA1RD_0LC1LC_---0RB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_710_03 : ~halts (TM_from_str "1RB0RF_1LC1LA_1LD0LC_1LE0LB_0RB1LG_0RD1RA_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RA_1RD0RC_1RE0RB_0LB1RG_0LD1LA_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_710_04 : ~halts (TM_from_str "1RB0RF_1LC1LA_1LD0LC_1LE0LB_0RF1LG_0RD1RA_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RA_1RD0RC_1RE0RB_0LF1RG_0LD1LA_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_710_05 : ~halts (TM_from_str "1RB0RF_1LC1LA_1LD0LC_1LE0LB_1RB1LG_0RD1RA_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RA_1RD0RC_1RE0RB_1LB1RG_0LD1LA_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_710_06 : ~halts (TM_from_str "1RB0RF_1LC1LA_1LG0LD_1RE0LE_0RB1LF_---0RG_0LD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RA_1RG0RD_1LE0RE_0LB1RF_---0LG_0RD1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_710_07 : ~halts (TM_from_str "1RB0RF_1LC1LB_---1LD_1LE1RF_0RF1RE_1RA0LG_1LF1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RB_---1RD_1RE1LF_0LF1LE_1LA0RG_1RF1RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_710_08 : ~halts (TM_from_str "1RB0RF_1LC1LB_0LD0LC_1LE1RB_1RA---_1RF0RG_1RE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RB_0RD0RC_1RE1LB_1LA---_1LF0LG_1LE1LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_710_09 : ~halts (TM_from_str "1RB0RF_1LC1LB_0LE0RD_1LG1LC_1LF0LD_1RA1LF_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RB_0RE0LD_1RG1RC_1RF0RD_1LA1RF_---1LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_710_10 : ~halts (TM_from_str "1RB0RF_1LC1LB_0RD0LB_1RE0LD_1RF---_1RG0LD_0RA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RB_0LD0RB_1LE0RD_1LF---_1LG0RD_0LA0LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_710_11 : ~halts (TM_from_str "1RB0RF_1LC1LB_0RE1LD_0LC1RF_1LB1RA_1LG0RD_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RB_0LE1RD_0RC1LF_1RB1LA_1RG0LD_---0RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_710_12 : ~halts (TM_from_str "1RB0RF_1LC1LB_0RE1LD_1RE0LB_---1RF_1LC1RG_1RA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RB_0LE1RD_1LE0RB_---1LF_1RC1LG_1LA1LC") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_710_13 : ~halts (TM_from_str "1RB0RF_1LC1LB_1LD1LA_0RE0LC_1RG0RA_1RD1RA_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RB_1RD1RA_0LE0RC_1LG0LA_1LD1LA_0LB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_710_14 : ~halts (TM_from_str "1RB0RF_1LC1LB_1RA1LD_1LE0LG_1RA1RE_0RC1RD_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RB_1LA1RD_1RE0RG_1LA1LE_0LC1LD_---1RF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_710_15 : ~halts (TM_from_str "1RB0RF_1LC1LB_1RA1LD_1LE0LG_1RA1RE_1RE1RD_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RB_1LA1RD_1RE0RG_1LA1LE_1LE1LD_---1RF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_710_16 : ~halts (TM_from_str "1RB0RF_1LC1LB_1RA1LD_1RE0LG_1RA0LF_1RE1RD_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RB_1LA1RD_1LE0RG_1LA0RF_1LE1LD_---1RF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_710_17 : ~halts (TM_from_str "1RB0RF_1LC1LB_1RE0LD_0LB1LG_1RA0RF_0RE1RA_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RB_1LE0RD_0RB1RG_1LA0LF_0LE1LA_0LB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_710_18 : ~halts (TM_from_str "1RB0RF_1LC1LB_1RE0LD_0LB1RD_---0RF_0RG1RA_1RA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RB_1LE0RD_0RB1LD_---0LF_0LG1LA_1LA0LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_710_19 : ~halts (TM_from_str "1RB0RF_1LC1LB_1RG1LD_1RE0LC_---1RA_1LF0RB_1RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RB_1LG1RD_1LE0RC_---1LA_1RF0LB_1LA0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_710_20 : ~halts (TM_from_str "1RB0RF_1LC1LC_0LD1LB_0RE0LD_1RA---_1RG1RF_0RE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RC_0RD1RB_0LE0RD_1LA---_1LG1LF_0LE0RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_710_21 : ~halts (TM_from_str "1RB0RF_1LC1LD_0LD0LB_1RE0LC_1RA1RC_1RG---_1RD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RD_0RD0RB_1LE0RC_1LA1LC_1LG---_1LD0RA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_710_22 : ~halts (TM_from_str "1RB0RF_1LC1LD_0LE1RB_0LB1LB_1LF1RA_1RG1RE_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RD_0RE1LB_0RB1RB_1RF1LA_1LG1LE_---1RA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_710_23 : ~halts (TM_from_str "1RB0RF_1LC1LD_0LF1LA_---1LE_1LB0RA_1RG0LE_0RE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RD_0RF1RA_---1RE_1RB0LA_1LG0RE_0LE1LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_710_24 : ~halts (TM_from_str "1RB0RF_1LC1LD_0RA0LD_0LE1LE_0LB0RE_1RG---_1RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RD_0LA0RD_0RE1RE_0RB0LE_1LG---_1LA0RB") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
