(* CTL7D_790.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 790) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_790_00 : ~halts (TM_from_str "1RB0LG_1LC1RC_0RE0LD_1LA---_1LD1RF_0LA0RA_1RC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LC_0LE0RD_1RA---_1RD1LF_0RA0LA_1LC1RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_790_01 : ~halts (TM_from_str "1RB0LG_1LC1RD_0RF1RD_0RB1RE_0LB1RC_---1RG_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LD_0LF1LD_0LB1LE_0RB1LC_---1LG_1RA1RG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_790_02 : ~halts (TM_from_str "1RB0LG_1LC1RF_---1LD_0LE0LE_1RF0LA_0RB0RA_1RB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LF_---1RD_0RE0RE_1LF0RA_0LB0LA_1LB1RG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_790_03 : ~halts (TM_from_str "1RB0LG_1LC1RF_0LA1LD_0LE0RA_0RF---_0RB0RD_0LF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LF_0RA1RD_0RE0LA_0LF---_0LB0LD_0RF0RD") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_790_04 : ~halts (TM_from_str "1RB0LG_1RC---_1LD1LF_1RE1RD_1LF0LE_1LA0RG_0LA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC---_1RD1RF_1LE1LD_1RF0RE_1RA0LG_0RA1LF") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_790_05 : ~halts (TM_from_str "1RB0LG_1RC---_1LD1RE_1LF0LC_0RC1LA_1RE0RG_1RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC---_1RD1LE_1RF0RC_0LC1RA_1LE0LG_1LE0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_790_06 : ~halts (TM_from_str "1RB0LG_1RC0RA_0LD0RE_1LG1RE_0RF---_1LF1RG_1LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LA_0RD0LE_1RG1LE_0LF---_1RF1LG_1RA0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_790_07 : ~halts (TM_from_str "1RB0LG_1RC0RA_1RD1RA_1RE1LD_1RF1RB_1LB---_1LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LA_1LD1LA_1LE1RD_1LF1LB_1RB---_1RA0RD") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_790_08 : ~halts (TM_from_str "1RB0LG_1RC0RC_1LD0RA_0LE0LD_0LF0LA_1RF1LA_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LC_1RD0LA_0RE0RD_0RF0RA_1LF1RA_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_790_09 : ~halts (TM_from_str "1RB0LG_1RC0RE_0LD1LC_1LA1LD_0RB0LF_1RE---_0LE1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LE_0RD1RC_1RA1RD_0LB0RF_1LE---_0RE1RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_790_10 : ~halts (TM_from_str "1RB0LG_1RC1LB_0RD0RE_1LA1RG_1LF1RE_0LC1LD_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1RB_0LD0LE_1RA1LG_1RF1LE_0RC1RD_---0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_790_11 : ~halts (TM_from_str "1RB0LG_1RC1RA_1RD1LF_1RE0RA_0LF---_0RD1LC_0LA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LA_1LD1RF_1LE0LA_0RF---_0LD1RC_0RA1RA") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_790_12 : ~halts (TM_from_str "1RB0LG_1RC1RB_1LD0LA_0LF0LE_1RA1LD_0RA0LC_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LB_1RD0RA_0RF0RE_1LA1RD_0LA0RC_---0LD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_790_13 : ~halts (TM_from_str "1RB0LG_1RC1RD_0LD1RE_1LE1LC_---0RF_1LG1RB_1LA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LD_0RD1LE_1RE1RC_---0LF_1RG1LB_1RA0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_790_14 : ~halts (TM_from_str "1RB0LG_1RC1RE_0LC1RD_0LE---_1LE0RF_1LG1RB_1LA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LE_0RC1LD_0RE---_1RE0LF_1RG1LB_1RA0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_790_15 : ~halts (TM_from_str "1RB0RA_0LC0LB_0RF0LD_1LE0RG_1RF---_1LC1RA_1LG1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0RB_0LF0RD_1RE0LG_1LF---_1RC1LA_1RG1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_790_16 : ~halts (TM_from_str "1RB0RA_0LC0LB_0RF1LD_1LE0LG_0LC---_1RA0RG_1RG1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0RB_0LF1RD_1RE0RG_0RC---_1LA0LG_1LG1RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_790_17 : ~halts (TM_from_str "1RB0RA_0LC0LB_0RF1LD_1LE1LG_1LB---_1RA1LE_1RC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0RB_0LF1RD_1RE1RG_1RB---_1LA1RE_1LC0LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_790_18 : ~halts (TM_from_str "1RB0RA_0LC0LB_0RG0LD_1RE0RE_1LE1LF_0RG---_1RA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0RB_0LG0RD_1LE0LE_1RE1RF_0LG---_1LA1RB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_790_19 : ~halts (TM_from_str "1RB0RA_0RC0LE_1LD1LE_1LE1LG_0RF0LD_0LC1RA_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC0RE_1RD1RE_1RE1RG_0LF0RD_0RC1LA_0RB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_790_20 : ~halts (TM_from_str "1RB0RA_0RC1RF_1LC0LD_1LE0LE_1RB1LD_0RG0LA_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC1LF_1RC0RD_1RE0RE_1LB1RD_0LG0RA_---1LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_790_21 : ~halts (TM_from_str "1RB0RA_1LC0RA_1LF0LD_1LE---_0LC1RG_1LG0LB_1RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0LA_1RF0RD_1RE---_0RC1LG_1RG0RB_1LA0LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_790_22 : ~halts (TM_from_str "1RB0RA_1LC1LD_---0LD_1RE0LE_0RF1LC_1LG1RE_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1RD_---0RD_1LE0RE_0LF1RC_1RG1LE_0RA---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_790_23 : ~halts (TM_from_str "1RB0RA_1LC1RC_0LD0LB_1RA0LE_0LB0RF_1RG0RD_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LC_0RD0RB_1LA0RE_0RB0LF_1LG0LD_0LF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_790_24 : ~halts (TM_from_str "1RB0RA_1LC1RE_1LE1LD_0LC1LG_1LA1RF_1LF0LA_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LE_1RE1RD_0RC1RG_1RA1LF_1RF0RA_0LE---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
