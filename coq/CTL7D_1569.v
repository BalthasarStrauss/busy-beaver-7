(* CTL7D_1569.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1569) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1569_00 : ~halts (TM_from_str "1RB1RD_1LC1LF_0RA1LB_0RE0LA_0LA1RE_0LB0LG_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RF_0LA1RB_0LE0RA_0RA1LE_0RB0RG_---0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1569_01 : ~halts (TM_from_str "1RB1RD_1LC1LF_0RA1LB_1LA0RE_1RG1RC_0LC0LB_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RF_0LA1RB_1RA0LE_1LG1LC_0RC0RB_---1LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1569_02 : ~halts (TM_from_str "1RB1RD_1LC1LF_0RA1LC_1RG0RE_1LF0RF_0LB1RD_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RF_0LA1RC_1LG0LE_1RF0LF_0RB1LD_---1LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1569_03 : ~halts (TM_from_str "1RB1RD_1LC1LF_0RE0LD_0RE0LG_1LB1RE_---0LA_1RB1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RF_0LE0RD_0LE0RG_1RB1LE_---0RA_1LB1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1569_04 : ~halts (TM_from_str "1RB1RD_1LC1LF_0RE0RA_1RC1RG_1LF---_1LD0LC_1LC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RF_0LE0LA_1LC1LG_1RF---_1RD0RC_1RC0RB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1569_05 : ~halts (TM_from_str "1RB1RD_1LC1LF_1LG1LD_1RE0LC_0LB0RA_1RF0LE_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RF_1RG1RD_1LE0RC_0RB0LA_1LF0RE_0LA---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1569_06 : ~halts (TM_from_str "1RB1RD_1LC1LF_1RA0LB_0RE---_1RG1LA_0LG1RC_0RC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RF_1LA0RB_0LE---_1LG1RA_0RG1LC_0LC0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1569_07 : ~halts (TM_from_str "1RB1RD_1LC1LG_0RA0LD_0RE0LF_1LB1RE_---1RE_1RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RG_0LA0RD_0LE0RF_1RB1LE_---1LE_1LA0RB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1569_08 : ~halts (TM_from_str "1RB1RD_1LC1LG_1LD0LB_1LE0RE_1RF0LA_---1RA_1LE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RG_1RD0RB_1RE0LE_1LF0RA_---1LA_1RE0RD") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1569_09 : ~halts (TM_from_str "1RB1RD_1LC1LG_1LD0LB_1RE1LD_1RF0LE_0LA0RA_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RG_1RD0RB_1LE1RD_1LF0RE_0RA0LA_---0RC") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1569_10 : ~halts (TM_from_str "1RB1RD_1LC1LG_1LD0LB_1RE1LD_1RF0LE_1RE0RA_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RG_1RD0RB_1LE1RD_1LF0RE_1LE0LA_---0RC") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1569_11 : ~halts (TM_from_str "1RB1RD_1LC1LG_1RA0LB_1RE0LC_0LG0RF_1LA---_0LD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RG_1LA0RB_1LE0RC_0RG0LF_1RA---_0RD0LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1569_12 : ~halts (TM_from_str "1RB1RD_1LC1LG_1RA0RD_1LC1RE_1LF0RD_---1LA_0LF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RG_1LA0LD_1RC1LE_1RF0LD_---1RA_0RF0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1569_13 : ~halts (TM_from_str "1RB1RD_1LC1LG_1RB0RA_0RE1RC_1RF0LF_1LE0LD_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RG_1LB0LA_0LE1LC_1LF0RF_1RE0RD_---1RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1569_14 : ~halts (TM_from_str "1RB1RD_1LC1RA_---0RA_1LE0RG_0LG1LF_0RF0LD_1RA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LA_---0LA_1RE0LG_0RG1RF_0LF0RD_1LA1RB") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1569_15 : ~halts (TM_from_str "1RB1RD_1LC1RA_---1LA_0RE1LG_0RF1RC_1LA0RD_1RB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LA_---1RA_0LE1RG_0LF1LC_1RA0LD_1LB0RG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1569_16 : ~halts (TM_from_str "1RB1RD_1LC1RA_1LE1LD_0RE0LC_1LG0RF_---0LC_0RB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LA_1RE1RD_0LE0RC_1RG0LF_---0RC_0LB0LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1569_17 : ~halts (TM_from_str "1RB1RD_1LC1RA_1RB1LC_0LE0LG_1LA1LF_---0RB_0LC1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LA_1LB1RC_0RE0RG_1RA1RF_---0LB_0RC1RD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1569_18 : ~halts (TM_from_str "1RB1RD_1LC1RA_1RD0LC_1LE---_1RF1RE_1LG0RG_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LA_1LD0RC_1RE---_1LF1LE_1RG0LG_1LA0RG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1569_19 : ~halts (TM_from_str "1RB1RD_1LC1RB_1LE1LD_1LB1LG_0LF0LE_1RF0RA_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LB_1RE1RD_1RB1RG_0RF0RE_1LF0LA_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1569_20 : ~halts (TM_from_str "1RB1RD_1LC1RB_1LF0LD_1LE0RF_1LC1LB_1RG0LA_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LB_1RF0RD_1RE0LF_1RC1RB_1LG0RA_---0LA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1569_21 : ~halts (TM_from_str "1RB1RD_1LC1RB_1LF1LD_0RE0RA_0LE0LC_1RC0LG_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LB_1RF1RD_0LE0LA_0RE0RC_1LC0RG_1RC---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1569_22 : ~halts (TM_from_str "1RB1RD_1LC1RB_1LF1LD_0RE0RA_0RA0LC_1RC0LG_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LB_1RF1RD_0LE0LA_0LA0RC_1LC0RG_1RC---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1569_23 : ~halts (TM_from_str "1RB1RD_1LC1RB_1LF1LD_0RE0RA_1LB0LC_0RA0LG_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LB_1RF1RD_0LE0LA_1RB0RC_0LA0RG_1RC---") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1569_24 : ~halts (TM_from_str "1RB1RD_1LC1RB_1LF1LD_0RE0RA_1LE0LC_1RC0LG_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LB_1RF1RD_0LE0LA_1RE0RC_1LC0RG_1RC---") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
