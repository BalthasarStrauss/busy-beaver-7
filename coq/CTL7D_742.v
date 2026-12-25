(* CTL7D_742.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 742) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_742_00 : ~halts (TM_from_str "1RB0RF_1LC1RE_0LA0LD_1RE0LE_0RB0LG_1RF1LD_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LE_0RA0RD_1LE0RE_0LB0RG_1LF1RD_---1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_742_01 : ~halts (TM_from_str "1RB0RF_1LC1RE_0LA0LD_1RE0LE_0RB1LG_1RF1LD_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LE_0RA0RD_1LE0RE_0LB1RG_1LF1RD_---0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_742_02 : ~halts (TM_from_str "1RB0RF_1LC1RE_0LD0LB_1RD0RA_1LD0LG_1LF0LE_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LE_0RD0RB_1LD0LA_1RD0RG_1RF0RE_---0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_742_03 : ~halts (TM_from_str "1RB0RF_1LC1RE_0LD0LC_1RD0RB_0LA1RA_1LF1RG_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LE_0RD0RC_1LD0LB_0RA1LA_1RF1LG_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_742_04 : ~halts (TM_from_str "1RB0RF_1LC1RE_0LD0LC_1RD1LB_0RA0LB_0RG0RC_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LE_0RD0RC_1LD1RB_0LA0RB_0LG0LC_0LE---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_742_05 : ~halts (TM_from_str "1RB0RF_1LC1RE_0LD1LB_1LA1LC_0RA0LD_1RG0RC_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LE_0RD1RB_1RA1RC_0LA0RD_1LG0LC_---0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_742_06 : ~halts (TM_from_str "1RB0RF_1LC1RE_0LD1LC_1RA0LD_---1LA_1RG1RF_0RD1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LE_0RD1RC_1LA0RD_---1RA_1LG1LF_0LD1LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_742_07 : ~halts (TM_from_str "1RB0RF_1LC1RE_0LG0LD_1LE0RB_0RA1RD_0LB---_1RD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LE_0RG0RD_1RE0LB_0LA1LD_0RB---_1LD0RA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_742_08 : ~halts (TM_from_str "1RB0RF_1LC1RE_0RE0LD_1LA1LG_1RA---_1RA0LF_1RG0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LE_0LE0RD_1RA1RG_1LA---_1LA0RF_1LG0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_742_09 : ~halts (TM_from_str "1RB0RF_1LC1RE_0RF0LD_1LA1LG_1RA---_1RA0LF_1RG0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LE_0LF0RD_1RA1RG_1LA---_1LA0RF_1LG0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_742_10 : ~halts (TM_from_str "1RB0RF_1LC1RE_1LD0LC_1RB0RG_0RF0RA_1RA0LB_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LE_1RD0RC_1LB0LG_0LF0LA_1LA0RB_---0LD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_742_11 : ~halts (TM_from_str "1RB0RF_1LC1RE_1LD0LD_1RA0LC_1LA1RG_1RA0RC_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LE_1RD0RD_1LA0RC_1RA1LG_1LA0LC_1LE---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_742_12 : ~halts (TM_from_str "1RB0RF_1LC1RE_1LE1LD_0RE0LE_1RA0LC_1RC1RG_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LE_1RE1RD_0LE0RE_1LA0RC_1LC1LG_0RB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_742_13 : ~halts (TM_from_str "1RB0RF_1LC1RE_1LE1LD_1LC0LC_1RF0RG_0LA1RA_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LE_1RE1RD_1RC0RC_1LF0LG_0RA1LA_---1LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_742_14 : ~halts (TM_from_str "1RB0RF_1LC1RE_1LE1LD_1LC0LC_1RF0RG_0LF1RA_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LE_1RE1RD_1RC0RC_1LF0LG_0RF1LA_---1LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_742_15 : ~halts (TM_from_str "1RB0RF_1LC1RE_1RA0LD_1RA1LB_0RC0LC_1RC1RG_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LE_1LA0RD_1LA1RB_0LC0RC_1LC1LG_1RE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_742_16 : ~halts (TM_from_str "1RB0RF_1LC1RE_1RE0LD_1LC0LC_1RA0RC_1RG---_0LB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LE_1LE0RD_1RC0RC_1LA0LC_1LG---_0RB0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_742_17 : ~halts (TM_from_str "1RB0RF_1LC1RE_1RE0LD_1LC0LC_1RA0RC_1RG---_0LB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LE_1LE0RD_1RC0RC_1LA0LC_1LG---_0RB1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_742_18 : ~halts (TM_from_str "1RB0RF_1LC1RE_1RE0LD_1LC0LC_1RA0RC_1RG---_0RA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LE_1LE0RD_1RC0RC_1LA0LC_1LG---_0LA1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_742_19 : ~halts (TM_from_str "1RB0RF_1LC1RE_1RE0LD_1LC0LC_1RA0RC_1RG---_1LC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LE_1LE0RD_1RC0RC_1LA0LC_1LG---_1RC1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_742_20 : ~halts (TM_from_str "1RB0RF_1LC1RF_0LG1LD_0LE1RF_1RF1LB_0RA0LC_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LF_0RG1RD_0RE1LF_1LF1RB_0LA0RC_1LE---") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_742_21 : ~halts (TM_from_str "1RB0RF_1LC1RF_1LD0LC_0LE1LD_1RF0LG_1RA0LE_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LF_1RD0RC_0RE1RD_1LF0RG_1LA0RE_---0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_742_22 : ~halts (TM_from_str "1RB0RF_1LC1RF_1LD0LC_0LE1LD_1RF1LG_1RA0LE_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LF_1RD0RC_0RE1RD_1LF1RG_1LA0RE_---0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_742_23 : ~halts (TM_from_str "1RB0RF_1LC1RF_1RD0LC_1LE0RB_0LB0LE_1RB1RG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LF_1LD0RC_1RE0LB_0RB0RE_1LB1LG_0RA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_742_24 : ~halts (TM_from_str "1RB0RF_1LC1RG_---0LD_1LE0LD_1LF1LE_1RA1LG_1RA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LG_---0RD_1RE0RD_1RF1RE_1LA1RG_1LA1LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
