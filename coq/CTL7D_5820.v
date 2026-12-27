(* CTL7D_5820.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5820) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5820_00 : ~halts (TM_from_str "1RB1LF_1RC0LG_0LD0RE_1RF0RE_0RF1RE_1LD1LA_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0RG_0RD0LE_1LF0LE_0LF1LE_1RD1RA_---1RB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5820_01 : ~halts (TM_from_str "1RB1LF_1RC0LG_0RD1RB_1LE1LD_0LA0RB_---0LD_0RB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0RG_0LD1LB_1RE1RD_0RA0LB_---0RD_0LB1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5820_02 : ~halts (TM_from_str "1RB1LF_1RC0RB_1LD0RE_1RE0LD_0LA0RG_0RB0LA_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LB_1RD0LE_1LE0RD_0RA0LG_0LB0RA_1LF---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5820_03 : ~halts (TM_from_str "1RB1LF_1RC1RF_0LC0RD_1LE0RA_0RF---_1RD1LG_1LF0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LF_0RC0LD_1RE0LA_0LF---_1LD1RG_1RF0RG") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5820_04 : ~halts (TM_from_str "1RB1LG_0LC0RE_1LA1LD_1LE0LC_1RE0RF_1LC1RF_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC0LE_1RA1RD_1RE0RC_1LE0LF_1RC1LF_0RB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5820_05 : ~halts (TM_from_str "1RB1LG_0RC---_1RD1LC_1LE1RB_0LG0LF_0LA0RB_0RF0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC---_1LD1RC_1RE1LB_0RG0RF_0RA0LB_0LF0RE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5820_06 : ~halts (TM_from_str "1RB1LG_0RC0RD_0LD0RA_1LB1LE_1LF---_0LC1LA_1RC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0LD_0RD0LA_1RB1RE_1RF---_0RC1RA_1LC0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5820_07 : ~halts (TM_from_str "1RB1LG_0RC1LB_0RD1RF_1LE0LF_0LA1LC_1RC0LB_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1RB_0LD1LF_1RE0RF_0RA1RC_1LC0RB_---0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5820_08 : ~halts (TM_from_str "1RB1LG_1LC0LE_1LA1LD_1LB---_0LB0RF_0RA1RA_1RG1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0RE_1RA1RD_1RB---_0RB0LF_0LA1LA_1LG1LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5820_09 : ~halts (TM_from_str "1RB1LG_1LC0RA_1LD0LD_1LE1LA_1RB0LF_0LC0RA_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LA_1RD0RD_1RE1RA_1LB0RF_0RC0LA_0LF---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5820_10 : ~halts (TM_from_str "1RB1LG_1LC0RE_0RA1LD_0RB1LF_1RA0LE_0LA0LC_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LE_0LA1RD_0LB1RF_1LA0RE_0RA0RC_---0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5820_11 : ~halts (TM_from_str "1RB1LG_1LC0RF_1RE0LD_0RD1LE_1RB0LA_1RE0RG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LF_1LE0RD_0LD1RE_1LB0RA_1LE0LG_0RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5820_12 : ~halts (TM_from_str "1RB1LG_1LC1RG_1LF0RD_0RB1LE_0RC---_1LA0LC_0LD1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LG_1RF0LD_0LB1RE_0LC---_1RA0RC_0RD1LF") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5820_13 : ~halts (TM_from_str "1RB1LG_1RC1LF_0RD1RA_1LD0RE_0LF1RE_---0LA_0LA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1RF_0LD1LA_1RD0LE_0RF1LE_---0RA_0RA1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5820_14 : ~halts (TM_from_str "1RB1RA_0RC0LG_1LD1RC_1RE1LF_0RA0LD_1LB1LE_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0RG_1RD1LC_1LE1RF_0LA0RD_1RB1RE_---0RD") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5820_15 : ~halts (TM_from_str "1RB1RA_0RC1LG_1LD---_1LE0LG_0RA1LF_1LD0LE_1LC0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC1RG_1RD---_1RE0RG_0LA1RF_1RD0RE_1RC0LG") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5820_16 : ~halts (TM_from_str "1RB1RA_0RC1RC_1LD0LF_0LA1LE_---1LF_0RA0LG_1LF1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC1LC_1RD0RF_0RA1RE_---1RF_0LA0RG_1RF1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5820_17 : ~halts (TM_from_str "1RB1RA_0RC1RE_0RD0LB_0RE0RG_1LF---_0LF1LA_1LG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC1LE_0LD0RB_0LE0LG_1RF---_0RF1RA_1RG0LC") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5820_18 : ~halts (TM_from_str "1RB1RA_1LC0LF_0LE1LD_1LB0LD_1RA1LE_0RF0RG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0RF_0RE1RD_1RB0RD_1LA1RE_0LF0LG_0LE---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5820_19 : ~halts (TM_from_str "1RB1RA_1LC0LG_0RA0LD_0RE1LF_1LB1LG_1LE0LC_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0RG_0LA0RD_0LE1RF_1RB1RG_1RE0RC_---0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5820_20 : ~halts (TM_from_str "1RB1RA_1LC0RA_---0LD_1LE1LF_1LF0LC_1LG0RB_0RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LA_---0RD_1RE1RF_1RF0RC_1RG0LB_0LA1LE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5820_21 : ~halts (TM_from_str "1RB1RA_1LC0RA_---1LD_0LE1LE_0RA0LF_0LG0LD_1RG1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LA_---1RD_0RE1RE_0LA0RF_0RG0RD_1LG1RB") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5820_22 : ~halts (TM_from_str "1RB1RA_1LC0RA_0RG1LD_0LE0LC_1LF1LB_0RB---_1LC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LA_0LG1RD_0RE0RC_1RF1RB_0LB---_1RC1LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5820_23 : ~halts (TM_from_str "1RB1RA_1LC0RB_1LE0LD_0RD1LE_0RA0LF_0LG1LC_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LB_1RE0RD_0LD1RE_0LA0RF_0RG1RC_---1RC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5820_24 : ~halts (TM_from_str "1RB1RA_1LC0RD_0RA1LD_0LC1LE_0RA0LF_0LG0LD_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LD_0LA1RD_0RC1RE_0LA0RF_0RG0RD_---1RC") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
