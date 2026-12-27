(* CTL7D_5884.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5884) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5884_00 : ~halts (TM_from_str "1RB0LD_0LC1RA_0RD1RC_1RE0LF_1LA0RG_1LD1LB_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC1LA_0LD1LC_1LE0RF_1RA0LG_1RD1RB_0LE---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5884_01 : ~halts (TM_from_str "1RB0LD_0RC---_1LD0RF_0LE0RA_1RA1LF_0LA1LG_0RC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC---_1RD0LF_0RE0LA_1LA1RF_0RA1RG_0LC0RD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5884_02 : ~halts (TM_from_str "1RB0LD_0RC0LE_1LC0LD_1RE0LD_1RF---_0RG0RA_1LG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0RE_1RC0RD_1LE0RD_1LF---_0LG0LA_1RG0LB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5884_03 : ~halts (TM_from_str "1RB0LD_0RC0RB_1LD1RB_0LE0RF_1LG1LF_0LA---_1LB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LB_1RD1LB_0RE0LF_1RG1RF_0RA---_1RB1RA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5884_04 : ~halts (TM_from_str "1RB0LD_1LC0LB_0LD0LB_1RE1RF_1RA0RF_0RG---_1LF1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0RB_0RD0RB_1LE1LF_1LA0LF_0LG---_1RF1LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5884_05 : ~halts (TM_from_str "1RB0LD_1LC0LB_0LD0LB_1RE1RF_1RA0RF_0RG---_1RD1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0RB_0RD0RB_1LE1LF_1LA0LF_0LG---_1LD1LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5884_06 : ~halts (TM_from_str "1RB0LD_1LC0RA_1LD1RC_0RE1LA_1RF---_1LG1LC_0RB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LA_1RD1LC_0LE1RA_1LF---_1RG1RC_0LB0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5884_07 : ~halts (TM_from_str "1RB0LD_1LC0RF_0LG1LD_0LE1RF_0RA1LB_0RA1RF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LF_0RG1RD_0RE1LF_0LA1RB_0LA1LF_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5884_08 : ~halts (TM_from_str "1RB0LD_1LC0RG_0LA1LD_0LE---_0LF1LB_0RF1RG_0RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LG_0RA1RD_0RE---_0RF1RB_0LF1LG_0LA1LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5884_09 : ~halts (TM_from_str "1RB0LD_1LC0RG_0LF1LD_0LE0RA_1RC1LB_---0RA_1RC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LG_0RF1RD_0RE0LA_1LC1RB_---0LA_1LC1LG") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5884_10 : ~halts (TM_from_str "1RB0LD_1LC0RG_0LF1LD_0LE1RA_1RC1LB_---0RA_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LG_0RF1RD_0RE1LA_1LC1RB_---0LA_0LA1LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5884_11 : ~halts (TM_from_str "1RB0LD_1LC0RG_0LF1LD_0LE1RG_1RC1LB_---0RA_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LG_0RF1RD_0RE1LG_1LC1RB_---0LA_0LA1LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5884_12 : ~halts (TM_from_str "1RB0LD_1LC1LF_1LA1RC_0RD1RE_1LB0RF_1LG0LA_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1RF_1RA1LC_0LD1LE_1RB0LF_1RG0RA_0LD---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5884_13 : ~halts (TM_from_str "1RB0LD_1LC1RB_0LG1LA_0RA1LE_0LF1LC_0LC---_1RD0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1LB_0RG1RA_0LA1RE_0RF1RC_0RC---_1LD0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5884_14 : ~halts (TM_from_str "1RB0LD_1LC1RB_0LG1LA_0RA1LE_0LF1LC_0LG---_1RD0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1LB_0RG1RA_0LA1RE_0RF1RC_0RG---_1LD0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5884_15 : ~halts (TM_from_str "1RB0LD_1LC1RB_0LG1LA_0RB1LE_0LF1LC_0RD---_1RD0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1LB_0RG1RA_0LB1RE_0RF1RC_0LD---_1LD0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5884_16 : ~halts (TM_from_str "1RB0LD_1LC1RB_0RA1LA_0LG1LE_0LF1LC_1RC---_1RC0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1LB_0LA1RA_0RG1RE_0RF1RC_1LC---_1LC0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5884_17 : ~halts (TM_from_str "1RB0LD_1LC1RB_0RB1LA_0LG1LE_1LF1LC_0RB---_1RC0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1LB_0LB1RA_0RG1RE_1RF1RC_0LB---_1LC0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5884_18 : ~halts (TM_from_str "1RB0LD_1LC1RD_1LC1LA_---1RE_0RF0LG_0RC0RE_1LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1LD_1RC1RA_---1LE_0LF0RG_0LC0LE_1RG1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5884_19 : ~halts (TM_from_str "1RB0LD_1LC1RE_0LA1RD_0RD0RB_1LF1RB_---1LG_1LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1LE_0RA1LD_0LD0LB_1RF1LB_---1RG_1RA0RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5884_20 : ~halts (TM_from_str "1RB0LD_1RC---_1LD1RF_0LA0LE_0LG0LC_0RB1RA_0RF1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC---_1RD1LF_0RA0RE_0RG0RC_0LB1LA_0LF1RA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5884_21 : ~halts (TM_from_str "1RB0LD_1RC0LE_1LA0RA_1LG1LB_1RC1LF_0LA---_0RG0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0RE_1RA0LA_1RG1RB_1LC1RF_0RA---_0LG0LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5884_22 : ~halts (TM_from_str "1RB0LD_1RC0LE_1LA1RG_0LA0LC_---0RF_0RG1RB_0RB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0RE_1RA1LG_0RA0RC_---0LF_0LG1LB_0LB0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5884_23 : ~halts (TM_from_str "1RB0LD_1RC0LF_1LA0RC_1LE1LD_1LC0LG_0LA0RB_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0RF_1RA0LC_1RE1RD_1RC0RG_0RA0LB_1RB---") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5884_24 : ~halts (TM_from_str "1RB0LD_1RC0LF_1LD1RA_1LE0LA_0RF0LG_0RB0RF_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0RF_1RD1LA_1RE0RA_0LF0RG_0LB0LF_---1LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
