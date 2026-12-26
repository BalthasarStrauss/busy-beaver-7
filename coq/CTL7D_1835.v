(* CTL7D_1835.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1835) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1835_00 : ~halts (TM_from_str "1RB1RA_0LC0RA_1LE1LD_0RE1LG_1LF0LE_1RA1RC_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RC0LA_1RE1RD_0LE1RG_1RF0RE_1LA1LC_---1RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1835_01 : ~halts (TM_from_str "1RB1RA_0LC0RC_1RG1LD_1RE1LE_0LF0LD_0RC1LC_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RC0LC_1LG1RD_1LE1RE_0RF0RD_0LC1RC_---1RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1835_02 : ~halts (TM_from_str "1RB1RA_0LC1RC_0RA1LD_0LE0LF_1LB---_1LC1LG_0LC1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RC1LC_0LA1RD_0RE0RF_1RB---_1RC1RG_0RC1RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1835_03 : ~halts (TM_from_str "1RB1RA_0LC1RC_1LF0LD_1LE1LC_0RA1LD_1LG0RA_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RC1LC_1RF0RD_1RE1RC_0LA1RD_1RG0LA_1RA---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1835_04 : ~halts (TM_from_str "1RB1RA_0LC1RF_1RE0LD_1LE0LB_1RA1LG_1LD0RC_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RC1LF_1LE0RD_1RE0RB_1LA1RG_1RD0LC_---1RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1835_05 : ~halts (TM_from_str "1RB1RA_0RC0RF_1RD0LG_1RE1RA_0LB---_1LG0RF_1LC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0LF_1LD0RG_1LE1LA_0RB---_1RG0LF_1RC0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1835_06 : ~halts (TM_from_str "1RB1RA_0RC1LG_1RD1RE_0LC1LA_1LF---_0LB1LF_0LC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC1RG_1LD1LE_0RC1RA_1RF---_0RB1RF_0RC0RG") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1835_07 : ~halts (TM_from_str "1RB1RA_0RC1RF_0LD1RG_0RE0LC_1LF0LB_1LG---_0RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC1LF_0RD1LG_0LE0RC_1RF0RB_1RG---_0LA0LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1835_08 : ~halts (TM_from_str "1RB1RA_0RC1RF_0LD1RG_0RE0LC_1LF1LF_1LG---_0RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC1LF_0RD1LG_0LE0RC_1RF1RF_1RG---_0LA0LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1835_09 : ~halts (TM_from_str "1RB1RA_1LC0LB_0RA1LD_0RD1LE_1LB0RF_1RB1RG_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0RB_0LA1RD_0LD1RE_1RB0LF_1LB1LG_---1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1835_10 : ~halts (TM_from_str "1RB1RA_1LC0LD_0RA1LB_1LB0RE_1RF1RG_1RD0LA_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0RD_0LA1RB_1RB0LE_1LF1LG_1LD0RA_---1RA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1835_11 : ~halts (TM_from_str "1RB1RA_1LC0LE_0RE1RD_1RG0RC_1LE0LF_0LD1LF_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0RE_0LE1LD_1LG0LC_1RE0RF_0RD1RF_1RA---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1835_12 : ~halts (TM_from_str "1RB1RA_1LC0RA_0RB0LD_1LE1LF_1LF0LG_0LC1LD_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LA_0LB0RD_1RE1RF_1RF0RG_0RC1RD_---0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1835_13 : ~halts (TM_from_str "1RB1RA_1LC0RB_1LD1LD_1LE1LG_1LF0LB_1RA0LF_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LB_1RD1RD_1RE1RG_1RF0RB_1LA0RF_---0RC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1835_14 : ~halts (TM_from_str "1RB1RA_1LC0RB_1LD1LD_1LE1LG_1LF1LC_1RA0LF_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LB_1RD1RD_1RE1RG_1RF1RC_1LA0RF_---0RC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1835_15 : ~halts (TM_from_str "1RB1RA_1LC0RB_1LE0LD_1RE1RB_1LF---_0LC0LG_1RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LB_1RE0RD_1LE1LB_1RF---_0RC0RG_1LA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1835_16 : ~halts (TM_from_str "1RB1RA_1LC0RD_0RA0LD_0LE0LC_1RF1RA_0RG---_0LC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LD_0LA0RD_0RE0RC_1LF1LA_0LG---_0RC0LE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1835_17 : ~halts (TM_from_str "1RB1RA_1LC0RD_1LF1LD_0LE0LC_0RA1LG_0RA1LC_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LD_1RF1RD_0RE0RC_0LA1RG_0LA1RC_0RF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1835_18 : ~halts (TM_from_str "1RB1RA_1LC0RD_1LG1LD_1LE0RF_1LF---_1RA0LB_1LF1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LD_1RG1RD_1RE0LF_1RF---_1LA0RB_1RF1LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1835_19 : ~halts (TM_from_str "1RB1RA_1LC0RE_---0LD_1RA0LG_0RF0RF_0LD1LD_1LF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LE_---0RD_1LA0RG_0LF0LF_0RD1RD_1RF0RC") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1835_20 : ~halts (TM_from_str "1RB1RA_1LC0RE_0RF0LD_1LA0LC_0RF1RG_1LG0LG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LE_0LF0RD_1RA0RC_0LF1LG_1RG0RG_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1835_21 : ~halts (TM_from_str "1RB1RA_1LC0RE_1LA0LD_1LB1LF_1LC0RA_1LA0LG_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LE_1RA0RD_1RB1RF_1RC0LA_1RA0RG_---0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1835_22 : ~halts (TM_from_str "1RB1RA_1LC0RE_1RF0LD_1RA0LC_1RF0RG_1RA0LA_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LE_1LF0RD_1LA0RC_1LF0LG_1LA0RA_1RD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1835_23 : ~halts (TM_from_str "1RB1RA_1LC0RG_0RD1LD_1LE0LC_1LF---_1RA0LB_0LC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LG_0LD1RD_1RE0RC_1RF---_1LA0RB_0RC0LF") (RWL_mod_FAR 40000 20000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1835_24 : ~halts (TM_from_str "1RB1RA_1LC0RG_1RE0LD_1LC0LC_1LA1RF_0LG---_1LD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LG_1LE0RD_1RC0RC_1RA1LF_0RG---_1RD0LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
