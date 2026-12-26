(* CTL7D_2336.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2336) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2336_00 : ~halts (TM_from_str "1RB1LE_0LC0RD_---1RD_0LE1RG_1RG1LF_1LA0LB_1RF0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC0LD_---1LD_0RE1LG_1LG1RF_1RA0RB_1LF0LD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2336_01 : ~halts (TM_from_str "1RB1LE_0LC0RE_---1LD_1LA1LC_1RG1LF_1RB0LA_1LA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC0LE_---1RD_1RA1RC_1LG1RF_1LB0RA_1RA1LG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2336_02 : ~halts (TM_from_str "1RB1LE_0LC0RE_1RD1LC_---1RA_1RF0LA_1LC0RG_0RC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC0LE_1LD1RC_---1LA_1LF0RA_1RC0LG_0LC1LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2336_03 : ~halts (TM_from_str "1RB1LE_0LC1RG_---0RD_1LE0LF_0LF0LD_1LA0LB_0RA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC1LG_---0LD_1RE0RF_0RF0RD_1RA0RB_0LA0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2336_04 : ~halts (TM_from_str "1RB1LE_0RC---_1RD0RC_1LA0RF_1LF0RG_0LG0RA_0LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC---_1LD0LC_1RA0LF_1RF0LG_0RG0LA_0RA0RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2336_05 : ~halts (TM_from_str "1RB1LE_0RC0LG_0RD1RA_0LE---_1RF0LA_0LA1LG_1LA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0RG_0LD1LA_0RE---_1LF0RA_0RA1RG_1RA1RF") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2336_06 : ~halts (TM_from_str "1RB1LE_0RC0RA_0LD1RG_1LA0RD_0LF---_1LC0LB_0RB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LA_0RD1LG_1RA0LD_0RF---_1RC0RB_0LB1RG") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2336_07 : ~halts (TM_from_str "1RB1LE_0RC0RG_1LD0RF_1LE0LC_1RC0LD_0RA0LD_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LG_1RD0LF_1RE0RC_1LC0RD_0LA0RD_1LF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2336_08 : ~halts (TM_from_str "1RB1LE_0RC0RG_1LD1RC_1LA1LA_1RF0LD_0LC0LF_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LG_1RD1LC_1RA1RA_1LF0RD_0RC0RF_---1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2336_09 : ~halts (TM_from_str "1RB1LE_0RC0RG_1RD0RF_1LA0LE_0LA0RD_1LA---_1RF0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LG_1LD0LF_1RA0RE_0RA0LD_1RA---_1LF0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2336_10 : ~halts (TM_from_str "1RB1LE_0RC1LC_0RD0LA_1LD0RE_1LG1RF_1RB0LB_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1RC_0LD0RA_1RD0LE_1RG1LF_1LB0RB_1RA---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2336_11 : ~halts (TM_from_str "1RB1LE_0RC1RB_1LD0RG_0RA0LF_1LF---_0LA1LD_1LC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LB_1RD0LG_0LA0RF_1RF---_0RA1RD_1RC0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2336_12 : ~halts (TM_from_str "1RB1LE_0RC1RE_1LD1RB_0LA0LG_0RF1LD_---1RC_1LA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LE_1RD1LB_0RA0RG_0LF1RD_---1LC_1RA1RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2336_13 : ~halts (TM_from_str "1RB1LE_0RC1RF_1LD0RD_1LA0LA_1RA0LD_1LC0RG_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LF_1RD0LD_1RA0RA_1LA0RD_1RC0LG_---0LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2336_14 : ~halts (TM_from_str "1RB1LE_0RC1RG_0RD0LC_1LE---_1LF0RA_1LG0LD_1LA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LG_0LD0RC_1RE---_1RF0LA_1RG0RD_1RA0LB") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2336_15 : ~halts (TM_from_str "1RB1LE_0RC1RG_1LD0RE_0LA1RB_1RD0LF_1LD0LC_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LG_1RD0LE_0RA1LB_1LD0RF_1RD0RC_0RA---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2336_16 : ~halts (TM_from_str "1RB1LE_1LC0RD_0RD0LC_1LA1RD_0LA1LF_0LG0RA_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LD_0LD0RC_1RA1LD_0RA1RF_0RG0LA_---0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2336_17 : ~halts (TM_from_str "1RB1LE_1LC0RD_0RD0LC_1LA1RD_0LA1LF_1LG0LA_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LD_0LD0RC_1RA1LD_0RA1RF_1RG0RA_---0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2336_18 : ~halts (TM_from_str "1RB1LE_1LC0RD_0RD0LC_1LA1RD_0LA1LF_1LG0RA_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LD_0LD0RC_1RA1LD_0RA1RF_1RG0LA_---0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2336_19 : ~halts (TM_from_str "1RB1LE_1LC0RD_0RD0LC_1LA1RD_1RE1LF_1LG0LA_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LD_0LD0RC_1RA1LD_1LE1RF_1RG0RA_---0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2336_20 : ~halts (TM_from_str "1RB1LE_1LC0RE_0LG1LD_0LE---_1RF0LC_0LA0RA_0RG1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LE_0RG1RD_0RE---_1LF0RC_0RA0LA_0LG1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2336_21 : ~halts (TM_from_str "1RB1LE_1LC1LA_1RD1LC_1LB0RC_1LG0LF_1LC0LA_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1RA_1LD1RC_1RB0LC_1RG0RF_1RC0RA_---1LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2336_22 : ~halts (TM_from_str "1RB1LE_1LC1LG_---1LD_0RE1RE_1LF1RD_0LA1LB_1LF0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1RG_---1RD_0LE1LE_1RF1LD_0RA1RB_1RF0RF") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2336_23 : ~halts (TM_from_str "1RB1LE_1LC1RB_0LG1LD_1RC1LE_1RF0LC_---0RA_1RE0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LB_0RG1RD_1LC1RE_1LF0RC_---0LA_1LE0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2336_24 : ~halts (TM_from_str "1RB1LE_1LC1RD_1LG1LA_0RF1RA_1RF0LC_---1RA_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LD_1RG1RA_0LF1LA_1LF0RC_---1LA_1RA1RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
