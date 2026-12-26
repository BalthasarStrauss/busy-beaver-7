(* CTL7D_1654.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1654) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1654_00 : ~halts (TM_from_str "1RB1LA_1LC1RE_---1LD_1RE1LG_0RF0LB_0LA1RA_0LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC1LE_---1RD_1LE1RG_0LF0RB_0RA1LA_0RA0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1654_01 : ~halts (TM_from_str "1RB1LA_1LC1RG_1LG1RD_0RC1LE_---0LF_1RD0LD_1LA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC1LG_1RG1LD_0LC1RE_---0RF_1LD0RD_1RA1RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1654_02 : ~halts (TM_from_str "1RB1LA_1RC0LB_1RD1LD_1RE0RC_1RF0RB_1LA1RG_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0RB_1LD1RD_1LE0LC_1LF0LB_1RA1LG_---1RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1654_03 : ~halts (TM_from_str "1RB1LA_1RC0LC_1RD0LB_0RE---_1RF1RG_1LB1RA_1LF0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0RC_1LD0RB_0LE---_1LF1LG_1RB1LA_1RF0LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1654_04 : ~halts (TM_from_str "1RB1LA_1RC0LE_0RD0RF_1LE0RC_0LD1RA_0RG---_0LC0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0RE_0LD0LF_1RE0LC_0RD1LA_0LG---_0RC0LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1654_05 : ~halts (TM_from_str "1RB1LA_1RC0LG_1RD1RA_0RE0LF_1RF0RB_1LA0RA_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0RG_1LD1LA_0LE0RF_1LF0LB_1RA0LA_---0RA") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1654_06 : ~halts (TM_from_str "1RB1LA_1RC0RA_1RD0RG_1LE1RA_1LF0LE_1LA0LF_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LA_1LD0LG_1RE1LA_1RF0RE_1RA0RF_1RF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1654_07 : ~halts (TM_from_str "1RB1LA_1RC0RA_1RD1RG_1LE1RA_1LF0LE_1LA0LF_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LA_1LD1LG_1RE1LA_1RF0RE_1RA0RF_1RD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1654_08 : ~halts (TM_from_str "1RB1LA_1RC0RD_1LA1LC_1LE1RD_1LF0LA_0RC1LG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LD_1RA1RC_1RE1LD_1RF0RA_0LC1RG_---0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1654_09 : ~halts (TM_from_str "1RB1LA_1RC0RD_1LA1RG_1RE0LD_0LF1RF_0RA1LD_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LD_1RA1LG_1LE0RD_0RF1LF_0LA1RD_0LB---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1654_10 : ~halts (TM_from_str "1RB1LA_1RC0RG_0RD0RA_1LE---_0LF1RF_0LG1LF_1RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LG_0LD0LA_1RE---_0RF1LF_0RG1RF_1LA0LE") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1654_11 : ~halts (TM_from_str "1RB1LA_1RC0RG_1LD0LE_---0LC_0LF0LE_1RF0RA_1LC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LG_1RD0RE_---0RC_0RF0RE_1LF0LA_1RC0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1654_12 : ~halts (TM_from_str "1RB1LA_1RC1LD_1LD0RE_1RG0LA_0RF1LE_---1LD_1LE0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1RD_1RD0LE_1LG0RA_0LF1RE_---1RD_1RE0LD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1654_13 : ~halts (TM_from_str "1RB1LA_1RC1LD_1LD0RE_1RG0LA_0RF1LE_---1LD_1LF0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1RD_1RD0LE_1LG0RA_0LF1RE_---1RD_1RF0LD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1654_14 : ~halts (TM_from_str "1RB1LA_1RC1LD_1LD0RE_1RG0LA_1RF1LE_---0RD_1LE1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1RD_1RD0LE_1LG0RA_1LF1RE_---0LD_1RE1RC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1654_15 : ~halts (TM_from_str "1RB1LA_1RC1RD_0LA0RE_---1RE_0RF0LG_1LC1LA_1LC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1LD_0RA0LE_---1LE_0LF0RG_1RC1RA_1RC1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1654_16 : ~halts (TM_from_str "1RB1LA_1RC1RE_1LD0RF_0RE0LA_0LA1LF_1RG1LD_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1LE_1RD0LF_0LE0RA_0RA1RF_1LG1RD_---0LD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1654_17 : ~halts (TM_from_str "1RB1LB_0LC---_1RE0LD_1LC0LA_0RG1LF_0LE0LE_1RD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RC---_1LE0RD_1RC0RA_0LG1RF_0RE0RE_1LD0LC") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1654_18 : ~halts (TM_from_str "1RB1LB_0LC0RD_1RE1LD_1LC0LA_1RF1RF_0RA1RG_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RC0LD_1LE1RD_1RC0RA_1LF1LF_0LA1LG_1LE---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1654_19 : ~halts (TM_from_str "1RB1LB_0LC0RG_---1RD_0RE0LD_1LF1LA_1LD0LG_1RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RC0LG_---1LD_0LE0RD_1RF1RA_1RD0RG_1LA0RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1654_20 : ~halts (TM_from_str "1RB1LB_0RC0LA_1RD0LA_0LE1RG_1RF1LE_---1RC_0RE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0RA_1LD0RA_0RE1LG_1LF1RE_---1LC_0LE0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1654_21 : ~halts (TM_from_str "1RB1LB_1LA1LC_1LE1RD_1RB0RC_0LD0LF_1LG1LB_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RA1RC_1RE1LD_1LB0LC_0RD0RF_1RG1RB_---0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1654_22 : ~halts (TM_from_str "1RB1LB_1LC0LB_1RD0LC_1RE0RF_0LA1RF_1LC1RG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0RB_1LD0RC_1LE0LF_0RA1LF_1RC1LG_0LE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1654_23 : ~halts (TM_from_str "1RB1LB_1LC0LE_0LG0LD_1RA0LF_0RC0RD_1LD0LC_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0RE_0RG0RD_1LA0RF_0LC0LD_1RD0RC_1LE---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1654_24 : ~halts (TM_from_str "1RB1LB_1LC0RE_0LG1RD_---0LE_1RF0LF_1RG1LD_1LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0LE_0RG1LD_---0RE_1LF0RF_1LG1RD_1RA0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
