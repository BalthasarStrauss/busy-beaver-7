(* CTL7D_1717.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1717) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1717_00 : ~halts (TM_from_str "1RB1LC_1RC1RC_1LD0LF_1LE0RA_1RF0LC_---1LG_0LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1LC_1RD0RF_1RE0LA_1LF0RC_---1RG_0RD1LG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1717_01 : ~halts (TM_from_str "1RB1LC_1RC1RF_1LA0LD_0RE1LA_0LC---_0RG0RD_1RD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1LF_1RA0RD_0LE1RA_0RC---_0LG0LD_1LD0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1717_02 : ~halts (TM_from_str "1RB1LD_0LC---_1LD0LD_1RE0LC_0RF1RG_1LC0RA_1LG0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC---_1RD0RD_1LE0RC_0LF1LG_1RC0LA_1RG0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1717_03 : ~halts (TM_from_str "1RB1LD_0LC0RE_0LG0LD_1RE0LC_0RF1RB_1LG---_1LA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC0LE_0RG0RD_1LE0RC_0LF1LB_1RG---_1RA1RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1717_04 : ~halts (TM_from_str "1RB1LD_0LC0RF_---1LD_0LE1LG_1LA0LE_1LA1RF_0LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC0LF_---1RD_0RE1RG_1RA0RE_1RA1LF_0RA0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1717_05 : ~halts (TM_from_str "1RB1LD_0LC1RE_1RA1LD_0LE1LC_1RF0LA_0RB0RG_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC1LE_1LA1RD_0RE1RC_1LF0RA_0LB0LG_---0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1717_06 : ~halts (TM_from_str "1RB1LD_0LC1RE_1RF0RD_1LA0LF_0RC0RG_1LA1LA_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC1LE_1LF0LD_1RA0RF_0LC0LG_1RA1RA_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1717_07 : ~halts (TM_from_str "1RB1LD_0RC0LD_1RD0LE_1RE1RG_1LC1LF_0LB1RC_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0RD_1LD0RE_1LE1LG_1RC1RF_0RB1LC_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1717_08 : ~halts (TM_from_str "1RB1LD_0RC0LE_0RD0RF_1LE0LG_1LD1RC_---0RB_0LA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0RE_0LD0LF_1RE0RG_1RD1LC_---0LB_0RA1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1717_09 : ~halts (TM_from_str "1RB1LD_0RC0LF_1RD0LA_1LE0RB_---1RB_1LG1LF_0LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0RF_1LD0RA_1RE0LB_---1LB_1RG1RF_0RA0RC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1717_10 : ~halts (TM_from_str "1RB1LD_0RC0RE_1LD0RA_0RE0RC_1RC0LF_1LG---_0LA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0LE_1RD0LA_0LE0LC_1LC0RF_1RG---_0RA1RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1717_11 : ~halts (TM_from_str "1RB1LD_0RC1LA_1LA0RG_1RF1LE_0LC---_0LA1LF_1LC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1RA_1RA0LG_1LF1RE_0RC---_0RA1RF_1RC0LF") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1717_12 : ~halts (TM_from_str "1RB1LD_0RC1RB_1LD0RG_1LE---_0LA1LF_0RA0LE_1LC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LB_1RD0LG_1RE---_0RA1RF_0LA0RE_1RC1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1717_13 : ~halts (TM_from_str "1RB1LD_0RC1RD_1LA---_1LE1RF_1RG1LA_1RG0LE_0RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LD_1RA---_1RE1LF_1LG1RA_1LG0RE_0LA0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1717_14 : ~halts (TM_from_str "1RB1LD_1LC---_1RE0LD_1LC1LG_1RA1RF_1RC0RC_0RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC---_1LE0RD_1RC1RG_1LA1LF_1LC0LC_0LA0RA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1717_15 : ~halts (TM_from_str "1RB1LD_1LC0LC_1RD1RC_0LE0LG_0LF1LF_0LA1LE_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0RC_1LD1LC_0RE0RG_0RF1RF_0RA1RE_---0LA") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1717_16 : ~halts (TM_from_str "1RB1LD_1LC0LE_---0RA_0LE0RE_1RF0LF_1RG1LB_1LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0RE_---0LA_0RE0LE_1LF0RF_1LG1RB_1RA0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1717_17 : ~halts (TM_from_str "1RB1LD_1LC0LF_0LE0LD_1LB0RG_1RA0LA_---0RE_1LB1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0RF_0RE0RD_1RB0LG_1LA0RA_---0LE_1RB1RC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1717_18 : ~halts (TM_from_str "1RB1LD_1LC0LG_1RD0RA_1LE0RC_1RF1LA_---1RG_1RE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0RG_1LD0LA_1RE0LC_1LF1RA_---1LG_1LE0RD") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1717_19 : ~halts (TM_from_str "1RB1LD_1LC0RD_0RA1LB_0LE0RG_1RF0LB_1RB---_0RF1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LD_0LA1RB_0RE0LG_1LF0RB_1LB---_0LF1LD") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1717_20 : ~halts (TM_from_str "1RB1LD_1LC0RE_1LD0LB_1RB1LF_0LA0RA_1LG---_1RB1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LE_1RD0RB_1LB1RF_0RA0LA_1RG---_1LB1RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1717_21 : ~halts (TM_from_str "1RB1LD_1LC0RG_0RA1RD_1RE0LA_1RC0LF_1RC1LA_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LG_0LA1LD_1LE0RA_1LC0RF_1LC1RA_0LE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1717_22 : ~halts (TM_from_str "1RB1LD_1LC0RG_0RD1RA_1RB1LE_1RF1LD_---0LE_1RC1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LG_0LD1LA_1LB1RE_1LF1RD_---0RE_1LC1LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1717_23 : ~halts (TM_from_str "1RB1LD_1LC0RG_1RG0RA_1RE0LE_0RB1LF_---0LD_0LD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LG_1LG0LA_1LE0RE_0LB1RF_---0RD_0RD1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1717_24 : ~halts (TM_from_str "1RB1LD_1LC1LA_1LA0RD_0LE1LD_1RF0LF_0RC1LG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1RA_1RA0LD_0RE1RD_1LF0RF_0LC1RG_---0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
