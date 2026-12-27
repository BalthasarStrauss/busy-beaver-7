(* CTL7D_2583.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2583) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2583_00 : ~halts (TM_from_str "1RB1LG_1RC1RD_0LD0RD_0RE0LE_1RF1LE_---1RA_1RC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1LD_0RD0LD_0LE0RE_1LF1RE_---1LA_1LC0RA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2583_01 : ~halts (TM_from_str "1RB1RA_0LC0RF_1LA0LD_0LE1LD_0LC1LG_1LC1RF_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RC0LF_1RA0RD_0RE1RD_0RC1RG_1RC1LF_---0LD") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2583_02 : ~halts (TM_from_str "1RB1RA_0LC0RG_1RA0RD_1LE0LE_0LF---_1LA1LC_1RC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RC0LG_1LA0LD_1RE0RE_0RF---_1RA1RC_1LC0LE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2583_03 : ~halts (TM_from_str "1RB1RA_0RC0RE_0LD0LF_1LE1LG_1RA0RF_---1LC_0LF1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0LE_0RD0RF_1RE1RG_1LA0LF_---1RC_0RF1RD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2583_04 : ~halts (TM_from_str "1RB1RA_0RC0RG_1LD0LE_1LE0LF_0RA0RF_1LD0LF_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0LG_1RD0RE_1RE0RF_0LA0LF_1RD0RF_0LF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2583_05 : ~halts (TM_from_str "1RB1RA_1LB0RC_0LC1RD_0RE0LA_1LF---_1LG0LG_1RD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RB0LC_0RC1LD_0LE0RA_1RF---_1RG0RG_1LD0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2583_06 : ~halts (TM_from_str "1RB1RA_1LC0LC_1RD1LB_0RA1RE_---0RF_1LC1RG_0RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0RC_1LD1RB_0LA1LE_---0LF_1RC1LG_0LA1LD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2583_07 : ~halts (TM_from_str "1RB1RA_1LC0RA_1RA0LD_1LE1LG_1RA0LF_0LC0LC_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LA_1LA0RD_1RE1RG_1LA0RF_0RC0RC_---1RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2583_08 : ~halts (TM_from_str "1RB1RA_1LC0RB_1RD0LC_1LE1LA_---1LF_0LG0LE_1RF1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LB_1LD0RC_1RE1RA_---1RF_0RG0RE_1LF1RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2583_09 : ~halts (TM_from_str "1RB1RA_1LC0RC_1RA0RD_---1LE_0LF0LD_1LC1LG_0LD1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LC_1LA0LD_---1RE_0RF0RD_1RC1RG_0RD1RF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2583_10 : ~halts (TM_from_str "1RB1RA_1LC0RC_1RG0LD_0RE0LC_0RF---_0LB0LF_1LA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LC_1LG0RD_0LE0RC_0LF---_0RB0RF_1RA1LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2583_11 : ~halts (TM_from_str "1RB1RA_1LC0RD_1LD1LB_1RA1LE_0LC0LF_---0LG_0RD0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LD_1RD1RB_1LA1RE_0RC0RF_---0RG_0LD0LD") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2583_12 : ~halts (TM_from_str "1RB1RA_1LC0RE_0RG0LD_1LA0LC_1RF0RG_1RA1RB_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LE_0LG0RD_1RA0RC_1LF0LG_1LA1LB_0RE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2583_13 : ~halts (TM_from_str "1RB1RA_1LC0RE_1RF0LD_1RA0LC_1RF1RG_1RA0LA_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LE_1LF0RD_1LA0RC_1LF1LG_1LA0RA_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2583_14 : ~halts (TM_from_str "1RB1RA_1LC0RF_1RE0LD_1LC0LC_1RA0RC_0RG---_0LD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LF_1LE0RD_1RC0RC_1LA0LC_0LG---_0RD0RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2583_15 : ~halts (TM_from_str "1RB1RA_1LC1LG_1LD0LC_0RE0LC_1RF1RD_1LA1LF_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1RG_1RD0RC_0LE0RC_1LF1LD_1RA1RF_---1RB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2583_16 : ~halts (TM_from_str "1RB1RA_1LC1RA_---0LD_1LE1LE_1LF0LC_0LG0LF_1RG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LA_---0RD_1RE1RE_1RF0RC_0RG0RF_1LG0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2583_17 : ~halts (TM_from_str "1RB1RA_1LC1RE_1RB0LD_1RA0LC_0RF1RG_1RA1RB_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LE_1LB0RD_1LA0RC_0LF1LG_1LA1LB_0RB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2583_18 : ~halts (TM_from_str "1RB1RA_1LC1RE_1RG0LD_1LA0LC_0LE0RF_1RG---_1LA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LE_1LG0RD_1RA0RC_0RE0LF_1LG---_1RA1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2583_19 : ~halts (TM_from_str "1RB1RA_1LC1RF_1LD0LD_0LE0LC_1RE0RB_1RG---_1LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LF_1RD0RD_0RE0RC_1LE0LB_1LG---_1RA0RB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2583_20 : ~halts (TM_from_str "1RB1RA_1LC1RG_1RE0LD_1LC0LC_1LA0RF_1RE1RE_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LG_1LE0RD_1RC0RC_1RA0LF_1LE1LE_1RF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2583_21 : ~halts (TM_from_str "1RB1RA_1RC0LF_0RD0LC_1RE1RG_1LC1LF_1LF1LE_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0RF_0LD0RC_1LE1LG_1RC1RF_1RF1RE_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2583_22 : ~halts (TM_from_str "1RB1RA_1RC0LF_1RD0RB_1LE0LG_---1LB_1LA0LG_1RA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0RF_1LD0LB_1RE0RG_---1RB_1RA0RG_1LA1RE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2583_23 : ~halts (TM_from_str "1RB1RA_1RC0LG_0LC0RD_0RE---_1RF0LG_1LG0LF_0RA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0RG_0RC0LD_0LE---_1LF0RG_1RG0RF_0LA1RE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2583_24 : ~halts (TM_from_str "1RB1RA_1RC0RB_1LD1LE_0RA1LC_0LF1LG_0RG---_0LB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LB_1RD1RE_0LA1RC_0RF1RG_0LG---_0RB0RE") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
