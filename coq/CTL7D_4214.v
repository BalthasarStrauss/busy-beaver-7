(* CTL7D_4214.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4214) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4214_00 : ~halts (TM_from_str "1RB0RG_0RC1LE_1LD0LB_1RC1RA_1RF1LB_---0RD_1LD1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1RE_1RD0RB_1LC1LA_1LF1RB_---0LD_1RD1LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4214_01 : ~halts (TM_from_str "1RB0RG_0RC1RB_1LD0RA_0LE0LC_1LF1LD_1LA0LD_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1LB_1RD0LA_0RE0RC_1RF1RD_1RA0RD_1LE---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4214_02 : ~halts (TM_from_str "1RB0RG_0RC1RC_1RD1RA_1LE1LD_0LF0LE_0RA0LB_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1LC_1LD1LA_1RE1RD_0RF0RE_0LA0RB_---1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4214_03 : ~halts (TM_from_str "1RB0RG_0RC1RD_1LD0RA_1LE0LC_1RF1LD_1LD0LG_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1LD_1RD0LA_1RE0RC_1LF1RD_1RD0RG_---1LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4214_04 : ~halts (TM_from_str "1RB0RG_1LB1RC_1RE0RD_1RC0LF_1LF0RA_1LD0LD_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RB1LC_1LE0LD_1LC0RF_1RF0LA_1RD0RD_1LB---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4214_05 : ~halts (TM_from_str "1RB0RG_1LC---_1RA1LD_1RE1LF_1RA0LD_1LE0LF_1RC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC---_1LA1RD_1LE1RF_1LA0RD_1RE0RF_1LC0LF") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4214_06 : ~halts (TM_from_str "1RB0RG_1LC---_1RF0LD_1RE0LC_1LF0RA_0LG0LC_1LD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC---_1LF0RD_1LE0RC_1RF0LA_0RG0RC_1RD1RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4214_07 : ~halts (TM_from_str "1RB0RG_1LC0LB_0RF1LD_0LE0RD_1LB1RA_1LE1RA_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0RB_0LF1RD_0RE0LD_1RB1LA_1RE1LA_1LC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4214_08 : ~halts (TM_from_str "1RB0RG_1LC0LD_---0LD_1LE0LG_1RF1LE_1LG0RE_0LA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0RD_---0RD_1RE0RG_1LF1RE_1RG0LE_0RA1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4214_09 : ~halts (TM_from_str "1RB0RG_1LC0LE_---1RD_1RF1LB_1RD0LD_0LA1LA_1LF1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0RE_---1LD_1LF1RB_1LD0RD_0RA1RA_1RF1LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4214_10 : ~halts (TM_from_str "1RB0RG_1LC0LF_1RF0RD_1RA1RE_0RC0LF_0LA1LB_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0RF_1LF0LD_1LA1LE_0LC0RF_0RA1RB_0RB---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4214_11 : ~halts (TM_from_str "1RB0RG_1LC0RD_1RD0RD_0LE1LD_1RF0LF_0RB1LG_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LD_1LD0LD_0RE1RD_1LF0RF_0LB1RG_---1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4214_12 : ~halts (TM_from_str "1RB0RG_1LC0RE_---1RD_1RE0LB_1LF0LA_0LG1LF_1RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LE_---1LD_1LE0RB_1RF0RA_0RG1RF_1LD0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4214_13 : ~halts (TM_from_str "1RB0RG_1LC0RE_1RF0LD_1RA0LC_1RF1RD_1RA0LA_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LE_1LF0RD_1LA0RC_1LF1LD_1LA0RA_0RF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4214_14 : ~halts (TM_from_str "1RB0RG_1LC1LG_---0LD_1RE0LE_0RF1LC_1LA1RE_1LA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1RG_---0RD_1LE0RE_0LF1RC_1RA1LE_1RA0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4214_15 : ~halts (TM_from_str "1RB0RG_1LC1RA_1RD0LC_1LE0RB_0RA0LF_0LB0LF_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LA_1LD0RC_1RE0LB_0LA0RF_0RB0RF_0RE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4214_16 : ~halts (TM_from_str "1RB0RG_1LC1RA_1RD0LC_1LE0RF_0LB0LE_1LC1RA_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LA_1LD0RC_1RE0LF_0RB0RE_1RC1LA_1LF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4214_17 : ~halts (TM_from_str "1RB0RG_1LC1RC_---1RD_1RA0LE_1RF1LE_0RD0LG_0LE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LC_---1LD_1LA0RE_1LF1RE_0LD0RG_0RE1RG") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4214_18 : ~halts (TM_from_str "1RB0RG_1LC1RE_1LA0LD_1RA0RF_1RA---_0LC0LF_1LF1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LE_1RA0RD_1LA0LF_1LA---_0RC0RF_1RF1LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4214_19 : ~halts (TM_from_str "1RB0RG_1LC1RE_1LA1LD_1LC0LC_1RB0RF_1RG1RB_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LE_1RA1RD_1RC0RC_1LB0LF_1LG1LB_---0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4214_20 : ~halts (TM_from_str "1RB0RG_1LC1RE_1RA1LD_0LC1LG_0RD0RF_1RB---_1RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LE_1LA1RD_0RC1RG_0LD0LF_1LB---_1LA0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4214_21 : ~halts (TM_from_str "1RB0RG_1LC1RF_0RC0LD_1LE1LB_0RB0LB_0RA---_0LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LF_0LC0RD_1RE1RB_0LB0RB_0LA---_0RA0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4214_22 : ~halts (TM_from_str "1RB0RG_1LC1RF_1LD0LB_0LE0LB_1LF---_0RA0LC_1RC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LF_1RD0RB_0RE0RB_1RF---_0LA0RC_1LC0LF") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4214_23 : ~halts (TM_from_str "1RB0RG_1RC---_0LD1LF_1RA1RE_1LE0LC_1LD0RD_1RC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC---_0RD1RF_1LA1LE_1RE0RC_1RD0LD_1LC0LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4214_24 : ~halts (TM_from_str "1RB0RG_1RC0LA_0RD---_0RE0RA_1LE0LF_0LB1RA_0RD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RA_0LD---_0LE0LA_1RE0RF_0RB1LA_0LD0RE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
