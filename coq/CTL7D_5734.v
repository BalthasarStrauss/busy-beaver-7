(* CTL7D_5734.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5734) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5734_00 : ~halts (TM_from_str "1RB1RF_1LC---_0LE0LD_1RC0LC_0RF0RB_0RG1LG_0LA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC---_0RE0RD_1LC0RC_0LF0LB_0LG1RG_0RA1LA") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5734_01 : ~halts (TM_from_str "1RB1RF_1LC0LC_0RD1LB_0RD1RE_1LA1RE_1RG0RA_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RC_0LD1RB_0LD1LE_1RA1LE_1LG0LA_---1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5734_02 : ~halts (TM_from_str "1RB1RF_1LC0LE_0RD1LB_0RA1RD_0RC1LB_1RG0LD_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RE_0LD1RB_0LA1LD_0LC1RB_1LG0RD_---1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5734_03 : ~halts (TM_from_str "1RB1RF_1LC0LE_1LD0LB_1RB1LD_0LG0RF_1RA0LD_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RE_1RD0RB_1LB1RD_0RG0LF_1LA0RD_---1LB") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5734_04 : ~halts (TM_from_str "1RB1RF_1LC0LE_1RD0LB_1RB1LD_0LG0RF_1RA0LD_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RE_1LD0RB_1LB1RD_0RG0LF_1LA0RD_---1LB") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5734_05 : ~halts (TM_from_str "1RB1RF_1LC0RA_0RE0LD_0LB0LA_1LF1RE_0LD0RG_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LA_0LE0RD_0RB0RA_1RF1LE_0RD0LG_---1LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5734_06 : ~halts (TM_from_str "1RB1RF_1LC1LB_---1LD_0RE0LF_0RF1LE_1RA0RG_0LE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RB_---1RD_0LE0RF_0LF1RE_1LA0LG_0RE1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5734_07 : ~halts (TM_from_str "1RB1RF_1LC1LE_0LF1LD_0RE0LG_0RA1LB_1RA0LB_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RE_0RF1RD_0LE0RG_0LA1RB_1LA0RB_---1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5734_08 : ~halts (TM_from_str "1RB1RF_1LC1LE_1RD0LB_0LG1RE_0RA0RC_1LA0RD_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RE_1LD0RB_0RG1LE_0LA0LC_1RA0LD_1RE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5734_09 : ~halts (TM_from_str "1RB1RF_1RC---_0LC1LD_0RE1LE_0RF0RG_0RG1RA_1LC1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC---_0RC1RD_0LE1RE_0LF0LG_0LG1LA_1RC1LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5734_10 : ~halts (TM_from_str "1RB1RF_1RC0LF_1LD0RA_0RF0LE_0RD1LB_1RC1LG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RF_1RD0LA_0LF0RE_0LD1RB_1LC1RG_0RD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5734_11 : ~halts (TM_from_str "1RB1RG_0RC---_1RD0LC_1LE0LD_0RF1LC_1RG0RE_1LA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC---_1LD0RC_1RE0RD_0LF1RC_1LG0LE_1RA0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5734_12 : ~halts (TM_from_str "1RB1RG_0RC0RB_1LD1LE_0LD1LA_1LF0RG_1LE1LB_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0LB_1RD1RE_0RD1RA_1RF0LG_1RE1RB_---1LA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5734_13 : ~halts (TM_from_str "1RB1RG_0RC0RE_1LD---_0LD1RA_1LF0RB_1LE0RA_0RE1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0LE_1RD---_0RD1LA_1RF0LB_1RE0LA_0LE1RF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5734_14 : ~halts (TM_from_str "1RB1RG_1LC0LB_0RG1LD_1RE1LB_1RA1RF_1LA1RF_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RB_0LG1RD_1LE1RB_1LA1LF_1RA1LF_---0LD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5734_15 : ~halts (TM_from_str "1RB1RG_1LC0LB_1LE0RD_---1LC_0RF0LG_0RC1RA_0LE1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RB_1RE0LD_---1RC_0LF0RG_0LC1LA_0RE1LF") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5734_16 : ~halts (TM_from_str "1RB1RG_1LC0LC_0LD1LC_0RE1RG_0RF1LE_---1RD_1RA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RC_0RD1RC_0LE1LG_0LF1RE_---1LD_1LA1RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5734_17 : ~halts (TM_from_str "1RB1RG_1LC0RA_0RA0RD_0LF1LE_0LD0RB_1LC0LF_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LA_0LA0LD_0RF1RE_0RD0LB_1RC0RF_1LC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5734_18 : ~halts (TM_from_str "1RB1RG_1LC0RC_1RD1LD_0LE0LD_0RF1RA_0RA1RF_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LC_1LD1RD_0RE0RD_0LF1LA_0LA1LF_---0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5734_19 : ~halts (TM_from_str "1RB1RG_1LC0RD_0LB1LD_1LE1LF_1RB0LE_0RA---_1LB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LD_0RB1RD_1RE1RF_1LB0RE_0LA---_1RB0LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5734_20 : ~halts (TM_from_str "1RB1RG_1LC0RE_0LE1LD_0LB0LD_0LF1RB_0RG---_1RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LE_0RE1RD_0RB0RD_0RF1LB_0LG---_1LA1LG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5734_21 : ~halts (TM_from_str "1RB1RG_1LC0RF_1LA0LD_1LE1LD_0LB---_0RG1LF_1RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LF_1RA0RD_1RE1RD_0RB---_0LG1RF_1LA0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5734_22 : ~halts (TM_from_str "1RB1RG_1LC1RF_1RE0LD_0LB0RC_0RA0RF_0LC1RF_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LF_1LE0RD_0RB0LC_0LA0LF_0RC1LF_1RB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5734_23 : ~halts (TM_from_str "1RB1RG_1LC1RF_1RE0LD_0LB0RC_0RA1RE_0LC1RF_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LF_1LE0RD_0RB0LC_0LA1LE_0RC1LF_1RB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5734_24 : ~halts (TM_from_str "1RB1RG_1RC0LB_0RD1LF_0LE1RF_1LB0RC_0RE1RA_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RB_0LD1RF_0RE1LF_1RB0LC_0LE1LA_1LA---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
