(* CTL7D_5840.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5840) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5840_00 : ~halts (TM_from_str "1RB1RE_0LC1RC_0RG1LD_1RA0LE_1RA0LF_0LD0LC_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC1LC_0LG1RD_1LA0RE_1LA0RF_0RD0RC_1LE---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5840_01 : ~halts (TM_from_str "1RB1RE_0RC0LG_0RD1RA_0LE1RC_1LF---_1LG0RC_1RF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0RG_0LD1LA_0RE1LC_1RF---_1RG0LC_1LF0RB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5840_02 : ~halts (TM_from_str "1RB1RE_1LC0RA_0RE0LD_0LB0LA_0LD0RF_1RG1RC_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LA_0LE0RD_0RB0RA_0RD0LF_1LG1LC_0RB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5840_03 : ~halts (TM_from_str "1RB1RE_1LC0RA_1LG0LD_1LE0RA_0RF0LC_---1RA_1LD1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LA_1RG0RD_1RE0LA_0LF0RC_---1LA_1RD1RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5840_04 : ~halts (TM_from_str "1RB1RE_1LC0RB_0LB1LD_0RA1RG_0RB0RF_1RC1RG_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LB_0RB1RD_0LA1LG_0LB0LF_1LC1LG_---1LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5840_05 : ~halts (TM_from_str "1RB1RE_1LC1LB_---1LD_1RD0LE_1RA0RF_0LG1LF_0RE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RB_---1RD_1LD0RE_1LA0LF_0RG1RF_0LE1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5840_06 : ~halts (TM_from_str "1RB1RE_1LC1LG_0RD1LB_---0RE_0RF0RA_1RA0LG_0LF0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RG_0LD1RB_---0LE_0LF0LA_1LA0RG_0RF0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5840_07 : ~halts (TM_from_str "1RB1RE_1LC1RD_1LE1LD_0LC0RG_1RA0LF_0RA1LF_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LD_1RE1RD_0RC0LG_1LA0RF_0LA1RF_---0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5840_08 : ~halts (TM_from_str "1RB1RE_1LC1RF_0LE1LD_1RA0LG_1RA0LF_0RA1LF_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LF_0RE1RD_1LA0RG_1LA0RF_0LA1RF_---1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5840_09 : ~halts (TM_from_str "1RB1RE_1RC0RA_1LD0LC_0RE0LC_1RG0RF_1RG---_0RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0LA_1RD0RC_0LE0RC_1LG0LF_1LG---_0LA1LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5840_10 : ~halts (TM_from_str "1RB1RE_1RC1RG_1RD1LC_0LC1RA_0RC0LF_0RB1LF_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC1LG_1LD1RC_0RC1LA_0LC0RF_0LB1RF_---0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5840_11 : ~halts (TM_from_str "1RB1RF_0LC0LE_0RA1LD_1LB0LD_0RC1RE_1RG1LE_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC0RE_0LA1RD_1RB0RD_0LC1LE_1LG1RE_---0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5840_12 : ~halts (TM_from_str "1RB1RF_0LC0LE_1LD1LC_0RE1LG_0LG0RF_0RA1LB_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC0RE_1RD1RC_0LE1RG_0RG0LF_0LA1RB_0RB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5840_13 : ~halts (TM_from_str "1RB1RF_0RC1LB_1LD1LG_1LE---_1RA0LC_1RA0LB_0RA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC1RB_1RD1RG_1RE---_1LA0RC_1LA0RB_0LA1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5840_14 : ~halts (TM_from_str "1RB1RF_1LC---_0RG0LD_1LE0LC_1RA1LD_1LE1RG_0RE1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC---_0LG0RD_1RE0RC_1LA1RD_1RE1LG_0LE1LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5840_15 : ~halts (TM_from_str "1RB1RF_1LC0LD_1RE0LD_0LB0RC_0RA1RE_1RG---_0LG0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RD_1LE0RD_0RB0LC_0LA1LE_1LG---_0RG0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5840_16 : ~halts (TM_from_str "1RB1RF_1LC0RA_0LF0LD_1LE0RC_0RB0LC_1RB0RG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LA_0RF0RD_1RE0LC_0LB0RC_1LB0LG_0LC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5840_17 : ~halts (TM_from_str "1RB1RF_1LC0RC_---0LD_1RE1LD_1LA0RF_1RA0LG_0RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LC_---0RD_1LE1RD_1RA0LF_1LA0RG_0LA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5840_18 : ~halts (TM_from_str "1RB1RF_1RC0LA_1LD0LF_1LC0RE_0RC1RE_1LG0RC_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RA_1RD0RF_1RC0LE_0LC1LE_1RG0LC_---0RB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5840_19 : ~halts (TM_from_str "1RB1RF_1RC0RD_1LD---_1RG0LE_1LF1LE_0RA0LB_0RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0LD_1RD---_1LG0RE_1RF1RE_0LA0RB_0LA1LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5840_20 : ~halts (TM_from_str "1RB1RF_1RC0RG_1LD1RE_0RD0LC_1RA---_0RB0RB_1LG0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0LG_1RD1LE_0LD0RC_1LA---_0LB0LB_1RG0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5840_21 : ~halts (TM_from_str "1RB1RG_0RC0RA_1RD1LG_1LE1RD_---1LF_0RD0LC_0RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0LA_1LD1RG_1RE1LD_---1RF_0LD0RC_0LB0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5840_22 : ~halts (TM_from_str "1RB1RG_1LB1LC_1RD1LE_0LA1RE_1LF0RD_0RG0LE_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RB1RC_1LD1RE_0RA1LE_1RF0LD_0LG0RE_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5840_23 : ~halts (TM_from_str "1RB1RG_1LC0LD_---1LD_1LE1LF_1RF0LA_0RB0RA_0RF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RD_---1RD_1RE1RF_1LF0RA_0LB0LA_0LF0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5840_24 : ~halts (TM_from_str "1RB1RG_1LC0RG_0RA0LD_1LE---_1LF0LE_0RB0LG_0LC1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LG_0LA0RD_1RE---_1RF0RE_0LB0RG_0RC1LF") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
