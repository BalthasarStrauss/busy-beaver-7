(* CTL7D_5514.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5514) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5514_00 : ~halts (TM_from_str "1RB1RA_1RC0RB_0RD0LG_1LE0RE_1LF---_1LG0LA_0RG1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LB_0LD0RG_1RE0LE_1RF---_1RG0RA_0LG1RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5514_01 : ~halts (TM_from_str "1RB1RA_1RC1RF_1LC0RD_0RE0RE_0RF0RC_1LG---_0LG1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC1LF_1RC0LD_0LE0LE_0LF0LC_1RG---_0RG1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5514_02 : ~halts (TM_from_str "1RB1RB_1RC0RB_1LD1RB_1LE1LC_0LG0LF_1RF1LA_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC0LB_1RD1LB_1RE1RC_0RG0RF_1LF1RA_0RC---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5514_03 : ~halts (TM_from_str "1RB1RC_0RC1LE_0RD1RA_1LE---_1LE0LF_1LG0LG_1RC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC1RE_0LD1LA_1RE---_1RE0RF_1RG0RG_1LC1RB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5514_04 : ~halts (TM_from_str "1RB1RC_0RC1LE_0RD1RA_1LE---_1RF0LG_1RC1LB_1LF0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC1RE_0LD1LA_1RE---_1LF0RG_1LC1RB_1RF0RF") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5514_05 : ~halts (TM_from_str "1RB1RC_1LA0RC_1LE0RD_1RE---_1LF0RG_0LF0LB_0RB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA0LC_1RE0LD_1LE---_1RF0LG_0RF0RB_0LB0LE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5514_06 : ~halts (TM_from_str "1RB1RC_1LC0LD_1LD0RA_1LF0LE_1LC0RG_0RE---_1RG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0RD_1RD0LA_1RF0RE_1RC0LG_0LE---_1LG1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5514_07 : ~halts (TM_from_str "1RB1RC_1LC0RA_0LG1LD_1LE0LF_0RB0LB_1LE---_1RB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LA_0RG1RD_1RE0RF_0LB0RB_1RE---_1LB1LG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5514_08 : ~halts (TM_from_str "1RB1RD_0LB1LC_0LD0RA_0RA1LE_0LF0LG_1RA0LC_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0RB1RC_0RD0LA_0LA1RE_0RF0RG_1LA0RC_1RF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5514_09 : ~halts (TM_from_str "1RB1RD_0LB1RC_1RD---_1LE0RD_1LG0LF_0RG1LF_0LE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0RB1LC_1LD---_1RE0LD_1RG0RF_0LG1RF_0RE1LA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5514_10 : ~halts (TM_from_str "1RB1RD_0LC0LB_1LF0RD_1RE1RF_1RC1LE_1RA0LG_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0RC0RB_1RF0LD_1LE1LF_1LC1RE_1LA0RG_---1RB") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5514_11 : ~halts (TM_from_str "1RB1RD_0LC1RC_0RG1LD_1RA0LE_---0LF_0LG0LC_1RD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0RC1LC_0LG1RD_1LA0RE_---0RF_0RG0RC_1LD0RE") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5514_12 : ~halts (TM_from_str "1RB1RD_0RC0LE_1RD0RA_1LE1RC_1LA1LF_1LB0LG_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC0RE_1LD0LA_1RE1LC_1RA1RF_1RB0RG_---0RC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5514_13 : ~halts (TM_from_str "1RB1RD_0RC0RB_1LD1RC_1LE0LA_---0LF_1LB1LG_1RC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC0LB_1RD1LC_1RE0RA_---0RF_1RB1RG_1LC0RD") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5514_14 : ~halts (TM_from_str "1RB1RD_1LC---_0LC1RA_1LD0RE_1LE0RF_1RE0RG_0RB0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC---_0RC1LA_1RD0LE_1RE0LF_1LE0LG_0LB0LD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5514_15 : ~halts (TM_from_str "1RB1RD_1LC0LE_0RD0LC_1RA0RA_0LA1LF_1LG1LB_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RE_0LD0RC_1LA0LA_0RA1RF_1RG1RB_---1LC") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5514_16 : ~halts (TM_from_str "1RB1RD_1LC0LE_0RD0LC_1RA0RA_0LG1LF_0LC1LB_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RE_0LD0RC_1LA0LA_0RG1RF_0RC1RB_---1LD") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5514_17 : ~halts (TM_from_str "1RB1RD_1LC0RD_1LE1RB_1LB0RB_1LF1LC_0LG1RA_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LD_1RE1LB_1RB0LB_1RF1RC_0RG1LA_0RC---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5514_18 : ~halts (TM_from_str "1RB1RD_1LC1LG_0LB1LD_0RE1RF_0RA1RF_1LB0RF_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RG_0RB1RD_0LE1LF_0LA1LF_1RB0LF_0RD---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5514_19 : ~halts (TM_from_str "1RB1RD_1LC1RG_0LE1RA_1LE0RD_1LC0LF_0RC1LF_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LG_0RE1LA_1RE0LD_1RC0RF_0LC1RF_1LD---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5514_20 : ~halts (TM_from_str "1RB1RD_1LC1RG_1LA1LD_1RA0LE_0RA1LF_1LF1LC_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LG_1RA1RD_1LA0RE_0LA1RF_1RF1RC_---0LA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5514_21 : ~halts (TM_from_str "1RB1RE_0LC1RC_0RD1LD_1RE0LG_1RA0RF_0LD0LC_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC1LC_0LD1RD_1LE0RG_1LA0LF_0RD0RC_---0RF") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5514_22 : ~halts (TM_from_str "1RB1RE_1LC0LF_1RD0LB_0RE1LD_1RA0LD_1LG0RE_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RF_1LD0RB_0LE1RD_1LA0RD_1RG0LE_---0RB") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5514_23 : ~halts (TM_from_str "1RB1RE_1LC0RA_0RB1LD_1LB0LG_1LD1RF_---1RB_0LC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LA_0LB1RD_1RB0RG_1RD1LF_---1LB_0RC0RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5514_24 : ~halts (TM_from_str "1RB1RE_1LC0RA_1RB0LD_0LE0LG_0RF1LD_0RB---_1RC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LA_1LB0RD_0RE0RG_0LF1RD_0LB---_1LC0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
