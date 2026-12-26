(* CTL7D_1221.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1221) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1221_00 : ~halts (TM_from_str "1RB1LA_0LC1LG_1RA1LD_1RE0LE_0RG1LF_---0LD_1LC1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RC1RG_1LA1RD_1LE0RE_0LG1RF_---0RD_1RC1LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1221_01 : ~halts (TM_from_str "1RB1LA_0RC0LC_0RD0LA_1RE0LD_0RF0RG_1LF1LC_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0RC_0LD0RA_1LE0RD_0LF0LG_1RF1RC_---1LD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1221_02 : ~halts (TM_from_str "1RB1LA_0RC0LE_1RD0LA_1LB1RG_1LF1LE_1LD1RF_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0RE_1LD0RA_1RB1LG_1RF1RE_1RD1LF_---1LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1221_03 : ~halts (TM_from_str "1RB1LA_0RC0LF_1RD0LA_1RE1RG_0LF1RC_0LA1LF_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0RF_1LD0RA_1LE1LG_0RF1LC_0RA1RF_---1LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1221_04 : ~halts (TM_from_str "1RB1LA_0RC0RA_1LD0LA_1LE1LE_1RC1LF_0LD0LG_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0LA_1RD0RA_1RE1RE_1LC1RF_0RD0RG_---1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1221_05 : ~halts (TM_from_str "1RB1LA_0RC1LE_1LD1RC_0LE1RG_---1LF_0LA0LD_1LE0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1RE_1RD1LC_0RE1LG_---1RF_0RA0RD_1RE0LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1221_06 : ~halts (TM_from_str "1RB1LA_0RC1LF_0RD0RB_1LD1LE_0LA0LG_0RE0RB_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1RF_0LD0LB_1RD1RE_0RA0RG_0LE0LB_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1221_07 : ~halts (TM_from_str "1RB1LA_0RC1RB_0LD1RF_0LE---_0LA1LE_1RG0LE_0RD1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1LB_0RD1LF_0RE---_0RA1RE_1LG0RE_0LD1LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1221_08 : ~halts (TM_from_str "1RB1LA_0RC1RF_1LD0LC_0LE0RC_0LF0LC_0RG0LD_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1LF_1RD0RC_0RE0LC_0RF0RC_0LG0RD_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1221_09 : ~halts (TM_from_str "1RB1LA_1LA0RC_0RG0RD_1LE1RB_1LF1LB_0LA0LE_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RA0LC_0LG0LD_1RE1LB_1RF1RB_0RA0RE_---1RD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1221_10 : ~halts (TM_from_str "1RB1LA_1LA0RC_1LD1RD_1LE0RG_---1LF_0LA0LD_1LD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RA0LC_1RD1LD_1RE0LG_---1RF_0RA0RD_1RD1LB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1221_11 : ~halts (TM_from_str "1RB1LA_1LA0RC_1RB1RD_1LE0RF_0LB1LF_0RG0LB_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RA0LC_1LB1LD_1RE0LF_0RB1RF_0LG0RB_---0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1221_12 : ~halts (TM_from_str "1RB1LA_1LC0RA_---0LD_1LE0RA_1RE0LF_0LC1LG_1RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_---0RD_1RE0LA_1LE0RF_0RC1RG_1LA0LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1221_13 : ~halts (TM_from_str "1RB1LA_1LC0RA_1LD1LC_0LE0LE_1LF0LG_1LA0RB_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_1RD1RC_0RE0RE_1RF0RG_1RA0LB_---1RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1221_14 : ~halts (TM_from_str "1RB1LA_1LC0RA_1LD1LC_1LA1RE_0LG1LF_1RE0LD_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_1RD1RC_1RA1LE_0RG1RF_1LE0RD_---0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1221_15 : ~halts (TM_from_str "1RB1LA_1LC0RA_1LD1LC_1LE0LF_1LF0RG_1LA0LG_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_1RD1RC_1RE0RF_1RF0LG_1RA0RG_---1RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1221_16 : ~halts (TM_from_str "1RB1LA_1LC0RE_1LA1LD_0LC0LF_0LF0RG_1RC---_0LA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LE_1RA1RD_0RC0RF_0RF0LG_1LC---_0RA1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1221_17 : ~halts (TM_from_str "1RB1LA_1LC0RF_1LF0LD_1LE---_1LF1LG_0RA0LC_1RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LF_1RF0RD_1RE---_1RF1RG_0LA0RC_1LA0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1221_18 : ~halts (TM_from_str "1RB1LA_1LC1LD_1RA1RB_---0LE_1RF0LF_0RG1LD_1LC1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC1RD_1LA1LB_---0RE_1LF0RF_0LG1RD_1RC1LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1221_19 : ~halts (TM_from_str "1RB1LA_1LC1LG_1LA1RD_0RB1LE_---0LF_1RD0LD_0RG1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC1RG_1RA1LD_0LB1RE_---0RF_1LD0RD_0LG1LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1221_20 : ~halts (TM_from_str "1RB1LA_1LC1RB_1LE1RD_0LA0RB_0LA1LF_0LC0LG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC1LB_1RE1LD_0RA0LB_0RA1RF_0RC0RG_---0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1221_21 : ~halts (TM_from_str "1RB1LA_1LC1RE_0LD1LC_0RA0LC_1RG0RF_1LC1RA_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC1LE_0RD1RC_0LA0RC_1LG0LF_1RC1LA_1LB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1221_22 : ~halts (TM_from_str "1RB1LA_1RC0LC_0LD0LB_1RE1RD_1RF---_0LA0RG_0RB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0RC_0RD0RB_1LE1LD_1LF---_0RA0LG_0LB1LG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1221_23 : ~halts (TM_from_str "1RB1LA_1RC0LD_1RD0RF_1LE0LE_1LF1LF_0LG0LA_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0RD_1LD0LF_1RE0RE_1RF1RF_0RG0RA_0LB---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1221_24 : ~halts (TM_from_str "1RB1LA_1RC0LE_1RD1RB_1LA0RF_1LA1LB_0RG---_0RC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0RE_1LD1LB_1RA0LF_1RA1RB_0LG---_0LC1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
