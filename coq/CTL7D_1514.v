(* CTL7D_1514.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1514) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1514_00 : ~halts (TM_from_str "1RB0LF_0RC1RB_1RD1RG_1LE0LD_1LA1LE_0LD1LG_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LB_1LD1LG_1RE0RD_1RA1RE_0RD1RG_---0LB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1514_01 : ~halts (TM_from_str "1RB0LF_0RC1RC_1LD0RG_1LE1LB_---0LF_1LA0LA_1LD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LC_1RD0LG_1RE1RB_---0RF_1RA0RA_1RD1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1514_02 : ~halts (TM_from_str "1RB0LF_0RC1RD_1LD1RF_1LE1RA_0LA1LE_1RD1LG_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LD_1RD1LF_1RE1LA_0RA1RE_1LD1RG_---0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1514_03 : ~halts (TM_from_str "1RB0LF_0RC1RE_0LD---_0LD1LA_1LD0RF_1RG1LF_0RB0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LE_0RD---_0RD1RA_1RD0LF_1LG1RF_0LB0LD") (RWL_mod_FAR 40000 20000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1514_04 : ~halts (TM_from_str "1RB0LF_0RC1RE_1RD1RG_1LE0RG_1RF1LF_1RA0LE_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LE_1LD1LG_1RE0LG_1LF1RF_1LA0RE_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1514_05 : ~halts (TM_from_str "1RB0LF_0RC1RG_0LD1RD_0RE---_1LF1RB_1LA0LA_1LG0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LG_0RD1LD_0LE---_1RF1LB_1RA0RA_1RG0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1514_06 : ~halts (TM_from_str "1RB0LF_0RC1RG_0RD---_1LD0LE_1RF0LA_1RB1RD_1RF1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LG_0LD---_1RD0RE_1LF0RA_1LB1LD_1LF1RF") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1514_07 : ~halts (TM_from_str "1RB0LF_0RC1RG_0RD---_1RE0RE_1LF0LG_1LA0LD_0RD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LG_0LD---_1LE0LE_1RF0RG_1RA0RD_0LD1LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1514_08 : ~halts (TM_from_str "1RB0LF_1LB1RC_1LD1RD_0RB1LE_1LA0LC_1LE0LG_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RB1LC_1RD1LD_0LB1RE_1RA0RC_1RE0RG_0LF---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1514_09 : ~halts (TM_from_str "1RB0LF_1LC---_1RE0LD_1LC0LA_1RA0RE_0LG0RC_1RB1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC---_1LE0RD_1RC0RA_1LA0LE_0RG0LC_1LB1RF") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1514_10 : ~halts (TM_from_str "1RB0LF_1LC0LE_0RE0RD_1RA1RC_1LF1RG_1LA0LE_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0RE_0LE0LD_1LA1LC_1RF1LG_1RA0RE_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1514_11 : ~halts (TM_from_str "1RB0LF_1LC0LG_0LD1LC_0RE0LB_1RA1LE_---1RD_1LA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0RG_0RD1RC_0LE0RB_1LA1RE_---1LD_1RA1RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1514_12 : ~halts (TM_from_str "1RB0LF_1LC0RB_1RE1LD_0LC0LG_0LA0RA_1LA0RD_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LB_1LE1RD_0RC0RG_0RA0LA_1RA0LD_0RE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1514_13 : ~halts (TM_from_str "1RB0LF_1LC0RC_---1RD_1LE0RD_1LF0RG_1RG0LG_1RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LC_---1LD_1RE0LD_1RF0LG_1LG0RG_1LA0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1514_14 : ~halts (TM_from_str "1RB0LF_1LC0RC_1RD1LA_1RE0RC_1RA---_0LG0LA_1RE1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LC_1LD1RA_1LE0LC_1LA---_0RG0RA_1LE1LB") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1514_15 : ~halts (TM_from_str "1RB0LF_1LC0RD_0LE1LA_0RB1LA_1RB---_1LG0LD_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LD_0RE1RA_0LB1RA_1LB---_1RG0RD_1RA1RG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1514_16 : ~halts (TM_from_str "1RB0LF_1LC0RD_0RD1RC_1LE0RE_0LF1RG_1RA0LA_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LD_0LD1LC_1RE0LE_0RF1LG_1LA0RA_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1514_17 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LA0LB_0RG0RE_1LB0RA_1LB0RB_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LD_1RA0RB_0LG0LE_1RB0LA_1RB0LB_---1LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1514_18 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LE0RD_0RB1LA_1LA---_1LG0LD_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LD_1RE0LD_0LB1RA_1RA---_1RG0RD_1RA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1514_19 : ~halts (TM_from_str "1RB0LF_1LC0RE_1LD1LB_1LE1LF_0RA1LG_1RE---_0RG0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LE_1RD1RB_1RE1RF_0LA1RG_1LE---_0LG0RB") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1514_20 : ~halts (TM_from_str "1RB0LF_1LC0RE_1LD1LD_1LE0LA_1RB0RA_1LG---_0LC1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LE_1RD1RD_1RE0RA_1LB0LA_1RG---_0RC1LD") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1514_21 : ~halts (TM_from_str "1RB0LF_1LC0RE_1LG1RD_1LE1RD_0RB1LA_1LD0LE_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LE_1RG1LD_1RE1LD_0LB1RA_1RD0RE_1RA---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1514_22 : ~halts (TM_from_str "1RB0LF_1LC0RF_0LD0LC_1RE0LA_0RA0RE_0RC0LG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LF_0RD0RC_1LE0RA_0LA0LE_0LC0RG_0RE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1514_23 : ~halts (TM_from_str "1RB0LF_1LC0RG_0RD1RC_1LE0LA_0LF---_1LA1LD_0RB0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LG_0LD1LC_1RE0RA_0RF---_1RA1RD_0LB0LC") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1514_24 : ~halts (TM_from_str "1RB0LF_1LC0RG_1LA0LD_0LE1RE_1RE0RA_1LA0LA_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LG_1RA0RD_0RE1LE_1LE0LA_1RA0RA_1LC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
