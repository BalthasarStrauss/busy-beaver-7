(* CTL7D_2370.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2370) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2370_00 : ~halts (TM_from_str "1RB1RE_1LC0RD_1LA0LB_0RA0RA_1LF0LE_0LB1LG_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LD_1RA0RB_0LA0LA_1RF0RE_0RB1RG_1LB---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2370_01 : ~halts (TM_from_str "1RB1RE_1LC0RE_0RF1LD_1LE---_0LC0LG_1RE0RA_1LF1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LE_0LF1RD_1RE---_0RC0RG_1LE0LA_1RF1LC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2370_02 : ~halts (TM_from_str "1RB1RE_1LC0RG_1RD1LD_1RA0LC_0RF0RC_1RC0LB_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LG_1LD1RD_1LA0RC_0LF0LC_1LC0RB_---0RB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2370_03 : ~halts (TM_from_str "1RB1RE_1LC1LB_0LE0LD_1LC0LD_1RF---_0RG1RG_1RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RB_0RE0RD_1RC0RD_1LF---_0LG1LG_1LA1LF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2370_04 : ~halts (TM_from_str "1RB1RE_1LC1LE_1LD1LB_1RA1LD_0RG0LF_---0RD_1LC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RE_1RD1RB_1LA1RD_0LG0RF_---0LD_1RC0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2370_05 : ~halts (TM_from_str "1RB1RE_1LC1LG_1LD0LC_1LE1LB_1LF0RA_1RE1LE_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RG_1RD0RC_1RE1RB_1RF0LA_1LE1RE_---0LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2370_06 : ~halts (TM_from_str "1RB1RE_1LC1RA_1RG0LD_0RE0LC_1LF---_0LB0LF_1LF0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LA_1LG0RD_0LE0RC_1RF---_0RB0RF_1RF0LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2370_07 : ~halts (TM_from_str "1RB1RE_1LC1RD_1LA1LC_1RA0RE_1RF0LE_0RG---_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LD_1RA1RC_1LA0LE_1LF0RE_0LG---_1LA0RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2370_08 : ~halts (TM_from_str "1RB1RE_1RC---_1RD0RG_1LE0LA_0LG0LF_0LD0LF_1RE0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC---_1LD0LG_1RE0RA_0RG0RF_0RD0RF_1LE0LB") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2370_09 : ~halts (TM_from_str "1RB1RE_1RC0LB_1LD0RD_1RA1LB_---0RF_0RB0LG_1LF1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0RB_1RD0LD_1LA1RB_---0LF_0LB0RG_1RF1LG") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2370_10 : ~halts (TM_from_str "1RB1RE_1RC0LD_1LD0RF_1LE1LB_1RA0LC_0RE0RG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0RD_1RD0LF_1RE1RB_1LA0RC_0LE0LG_0RD---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2370_11 : ~halts (TM_from_str "1RB1RE_1RC0RA_0LD0RE_0LE1LE_1RF0LD_0RG0RA_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0LA_0RD0LE_0RE1RE_1LF0RD_0LG0LA_1LA---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2370_12 : ~halts (TM_from_str "1RB1RE_1RC0RF_1RD---_1LE1RA_0LG0LF_1LE0LE_1RG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0LF_1LD---_1RE1LA_0RG0RF_1RE0RE_1LG0LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2370_13 : ~halts (TM_from_str "1RB1RE_1RC0RG_1LD---_1LF0RA_1LA0RC_0LE0LD_1RB1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0LG_1RD---_1RF0LA_1RA0LC_0RE0RD_1LB1LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2370_14 : ~halts (TM_from_str "1RB1RE_1RC1LD_0LB---_1LE0LB_1RF0LD_1RA1RG_0RE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC1RD_0RB---_1RE0RB_1LF0RD_1LA1LG_0LE1LG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2370_15 : ~halts (TM_from_str "1RB1RE_1RC1RA_0LD0RA_0RB1LC_0RF---_1LG0LF_0RD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC1LA_0RD0LA_0LB1RC_0LF---_1RG0RF_0LD0RF") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2370_16 : ~halts (TM_from_str "1RB1RE_1RC1RF_0RD0RG_1LE0RE_0LF0LE_1RA1LE_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC1LF_0LD0LG_1RE0LE_0RF0RE_1LA1RE_1RC---") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2370_17 : ~halts (TM_from_str "1RB1RF_0LB0RC_1RD0LE_0RE0RA_1LF0LG_1LC0LF_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RB0LC_1LD0RE_0LE0LA_1RF0RG_1RC0RF_1RB---") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2370_18 : ~halts (TM_from_str "1RB1RF_0LC---_1LD1LC_1RE0LC_0RA1LA_1RG0RF_0LD0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC---_1RD1RC_1LE0RC_0LA1RA_1LG0LF_0RD0LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2370_19 : ~halts (TM_from_str "1RB1RF_0LC---_1RE1LD_1LC0LA_0LC0RF_0RC0RG_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC---_1LE1RD_1RC0RA_0RC0LF_0LC0LG_1LA0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2370_20 : ~halts (TM_from_str "1RB1RF_0LC0LD_1RA1LD_1RE1LC_1RG0RC_0RB0LB_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC0RD_1LA1RD_1LE1RC_1LG0LC_0LB0RB_---1RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2370_21 : ~halts (TM_from_str "1RB1RF_0LC1LG_0RE0LD_1LC1LA_1RA1LE_0RE0RC_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC1RG_0LE0RD_1RC1RA_1LA1RE_0LE0LC_---1RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2370_22 : ~halts (TM_from_str "1RB1RF_0LC1RC_1RA1LD_1LE1LF_1LF0RG_1LB0LE_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC1LC_1LA1RD_1RE1RF_1RF0LG_1RB0RE_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2370_23 : ~halts (TM_from_str "1RB1RF_0LC1RE_0LE1LD_1LA0LB_1LF0RA_0RB1RG_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC1LE_0RE1RD_1RA0RB_1RF0LA_0LB1LG_---1RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2370_24 : ~halts (TM_from_str "1RB1RF_0RC---_1LD0RF_1LE0LD_0LA0LC_1RC1RG_1RE1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC---_1RD0LF_1RE0RD_0RA0RC_1LC1LG_1LE1LB") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
