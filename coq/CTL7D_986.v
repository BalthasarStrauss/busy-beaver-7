(* CTL7D_986.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 986) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_986_00 : ~halts (TM_from_str "1RB1LC_1LC1LG_1RC0RD_1RE1LD_---1RF_1LB0RA_0LB0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1RG_1LC0LD_1LE1RD_---1LF_1RB0LA_0RB0LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_986_01 : ~halts (TM_from_str "1RB1LC_1LC1LG_1RC0RD_1RE1LD_---1RF_1LB0RA_1RB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1RG_1LC0LD_1LE1RD_---1LF_1RB0LA_1LB0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_986_02 : ~halts (TM_from_str "1RB1LC_1LC1RA_1RB0LD_1LA1LE_1RG1LF_0RB1LD_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1LA_1LB0RD_1RA1RE_1LG1RF_0LB1RD_---0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_986_03 : ~halts (TM_from_str "1RB1LC_1LC1RB_0LG0RD_---1RE_1LF1RG_1LA0LE_0LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1LB_0RG0LD_---1LE_1RF1LG_1RA0RE_0RD0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_986_04 : ~halts (TM_from_str "1RB1LC_1LC1RB_0RF0LD_1LE1LG_0LB0RB_0RA1RC_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1LB_0LF0RD_1RE1RG_0RB0LB_0LA1LC_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_986_05 : ~halts (TM_from_str "1RB1LC_1LC1RB_1RA1LD_1LE0LC_1RF0RA_---0RG_0RF1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1LB_1LA1RD_1RE0RC_1LF0LA_---0LG_0LF1LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_986_06 : ~halts (TM_from_str "1RB1LC_1LC1RB_1RE1LD_1LB1LF_0LG0RA_---0LC_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1LB_1LE1RD_1RB1RF_0RG0LA_---0RC_0RA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_986_07 : ~halts (TM_from_str "1RB1LC_1LC1RD_0LF1LA_1RG0RE_1LC1RA_0RA0LC_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1LD_0RF1RA_1LG0LE_1RC1LA_0LA0RC_0RE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_986_08 : ~halts (TM_from_str "1RB1LC_1LC1RD_0LF1LA_1RG0RE_1LC1RA_0RA0LC_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1LD_0RF1RA_1LG0LE_1RC1LA_0LA0RC_0LC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_986_09 : ~halts (TM_from_str "1RB1LC_1LC1RD_0LF1LA_1RG0RE_1LC1RA_1RB0LC_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1LD_0RF1RA_1LG0LE_1RC1LA_1LB0RC_0LC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_986_10 : ~halts (TM_from_str "1RB1LC_1LC1RD_0LF1LA_1RG0RE_1LC1RA_1RE0LC_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1LD_0RF1RA_1LG0LE_1RC1LA_1LE0RC_0LC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_986_11 : ~halts (TM_from_str "1RB1LC_1LC1RD_0LF1LA_1RG0RE_1LF1RA_0RA0LC_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1LD_0RF1RA_1LG0LE_1RF1LA_0LA0RC_1LB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_986_12 : ~halts (TM_from_str "1RB1LC_1LC1RD_0LG1LA_0RF0RE_0LF1RA_0RB---_0LE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1LD_0RG1RA_0LF0LE_0RF1LA_0LB---_0RE0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_986_13 : ~halts (TM_from_str "1RB1LC_1LC1RD_1LA0LB_0RA1RE_0RF0RG_0LB0RB_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1LD_1RA0RB_0LA1LE_0LF0LG_0RB0LB_---0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_986_14 : ~halts (TM_from_str "1RB1LC_1LC1RD_1LA0LB_0RA1RE_0RF0RG_0LB0RB_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1LD_1RA0RB_0LA1LE_0LF0LG_0RB0LB_---0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_986_15 : ~halts (TM_from_str "1RB1LC_1LC1RD_1LA0LB_0RA1RE_0RF0RG_0LB0RB_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1LD_1RA0RB_0LA1LE_0LF0LG_0RB0LB_---1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_986_16 : ~halts (TM_from_str "1RB1LC_1LC1RD_1LA0LB_0RA1RE_0RF0RG_0LF0RB_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1LD_1RA0RB_0LA1LE_0LF0LG_0RF0LB_---1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_986_17 : ~halts (TM_from_str "1RB1LC_1LC1RD_1LA0LB_0RA1RE_0RF0RG_0RA0RB_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1LD_1RA0RB_0LA1LE_0LF0LG_0LA0LB_---1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_986_18 : ~halts (TM_from_str "1RB1LC_1LC1RD_1LA0LB_0RA1RE_0RF1RG_0LB0RB_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1LD_1RA0RB_0LA1LE_0LF1LG_0RB0LB_---0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_986_19 : ~halts (TM_from_str "1RB1LC_1LC1RD_1LA0LB_0RA1RE_0RF1RG_0LF0RB_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1LD_1RA0RB_0LA1LE_0LF1LG_0RF0LB_---0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_986_20 : ~halts (TM_from_str "1RB1LC_1LC1RD_1LA0LB_1LA1RE_0RF0RG_0LB0RB_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1LD_1RA0RB_1RA1LE_0LF0LG_0RB0LB_---1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_986_21 : ~halts (TM_from_str "1RB1LC_1LC1RD_1LA0LB_1LA1RE_0RF0RG_0RA0RB_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1LD_1RA0RB_1RA1LE_0LF0LG_0LA0LB_---0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_986_22 : ~halts (TM_from_str "1RB1LC_1LC1RD_1LE1LA_---0RC_0RF0LG_1RE1RG_1RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1LD_1RE1RA_---0LC_0LF0RG_1LE1LG_1LB0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_986_23 : ~halts (TM_from_str "1RB1LC_1LC1RD_1LG1LA_1RF0RE_0LF0RB_1RA0LC_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1LD_1RG1RA_1LF0LE_0RF0LB_1LA0RC_0RA---") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_986_24 : ~halts (TM_from_str "1RB1LC_1LC1RD_1RG1RB_1LE0LG_1LF1LE_1RG0LD_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1LD_1LG1LB_1RE0RG_1RF1RE_1LG0RD_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
