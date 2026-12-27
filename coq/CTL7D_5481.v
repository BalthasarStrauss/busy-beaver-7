(* CTL7D_5481.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5481) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5481_00 : ~halts (TM_from_str "1RB0LA_1RC0RD_1RD0RE_1LE1RB_1LF1LA_1LG0LE_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LD_1LD0LE_1RE1LB_1RF1RA_1RG0RE_---1RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5481_01 : ~halts (TM_from_str "1RB0LB_0LC0RC_1RG1LD_0LE0LD_0RF0LF_0RB0LC_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC0LC_1LG1RD_0RE0RD_0LF0RF_0LB0RC_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5481_02 : ~halts (TM_from_str "1RB0LB_0RC0LG_0RD1LA_1RE1RD_1RF---_1LC1RD_0RE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC0RG_0LD1RA_1LE1LD_1LF---_1RC1LD_0LE0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5481_03 : ~halts (TM_from_str "1RB0LB_0RC0RD_1LD0LG_0LE0RA_0RA0LF_1LA0LG_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC0LD_1RD0RG_0RE0LA_0LA0RF_1RA0RG_1RE---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5481_04 : ~halts (TM_from_str "1RB0LB_1LC0RF_0RF0LD_1LE---_1LB0RG_1RE0RA_1RF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LF_0LF0RD_1RE---_1RB0LG_1LE0LA_1LF0RD") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5481_05 : ~halts (TM_from_str "1RB0LB_1LC0RF_1LA1LD_1LE---_0LC0RG_1RG0LD_0RB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LF_1RA1RD_1RE---_0RC0LG_1LG0RD_0LB0LF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5481_06 : ~halts (TM_from_str "1RB0LB_1LC1LA_1RD1LC_1LC1RE_0RG1RF_0LA1LB_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1RA_1LD1RC_1RC1LE_0LG1LF_0RA1RB_---0LC") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5481_07 : ~halts (TM_from_str "1RB0LB_1LC1RC_1RE0LD_0RA0LF_1RA1LG_---1LG_0RC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LC_1LE0RD_0LA0RF_1LA1RG_---1RG_0LC0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5481_08 : ~halts (TM_from_str "1RB0LB_1LC1RF_0RF0LD_1RE0LC_1LD1RA_0RE1LG_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LF_0LF0RD_1LE0RC_1RD1LA_0LE1RG_---1RB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5481_09 : ~halts (TM_from_str "1RB0LB_1RC0LD_1LD0RE_0RC1LB_1RF0LA_1RG1RE_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RD_1RD0LE_0LC1RB_1LF0RA_1LG1LE_1RE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5481_10 : ~halts (TM_from_str "1RB0LB_1RC0LE_1RD1RF_1LE0RA_0RD1LB_1RG---_1LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RE_1LD1LF_1RE0LA_0LD1RB_1LG---_1RA0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5481_11 : ~halts (TM_from_str "1RB0LC_0LB1LC_1LD1RF_1RE0LB_0RE1RC_0RA0RG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RB1RC_1RD1LF_1LE0RB_0LE1LC_0LA0LG_0LE---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5481_12 : ~halts (TM_from_str "1RB0LC_0LC1RA_0LG0LD_1LE0RD_1LF---_0RA1LA_1RF0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC1LA_0RG0RD_1RE0LD_1RF---_0LA1RA_1LF0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5481_13 : ~halts (TM_from_str "1RB0LC_0LC1RD_1LD1LB_1RE0RC_---0RF_0RA1RG_1LC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC1LD_1RD1RB_1LE0LC_---0LF_0LA1LG_1RC0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5481_14 : ~halts (TM_from_str "1RB0LC_0RC0RA_0LD0RA_0RE0LG_0LF1LB_1LD---_1LA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LA_0RD0LA_0LE0RG_0RF1RB_1RD---_1RA1RF") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5481_15 : ~halts (TM_from_str "1RB0LC_0RC0RA_0LD0RA_1LE0LF_0RB0LF_1LA1LG_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LA_0RD0LA_1RE0RF_0LB0RF_1RA1RG_1RE---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5481_16 : ~halts (TM_from_str "1RB0LC_0RC0RA_0LD0RG_1LE0LF_0RB1RF_1LA1LD_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LA_0RD0LG_1RE0RF_0LB1LF_1RA1RD_0RB---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5481_17 : ~halts (TM_from_str "1RB0LC_0RC1RB_1RD1LD_1LE0LG_0RB1LF_1RD0LE_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1LB_1LD1RD_1RE0RG_0LB1RF_1LD0RE_---1RA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5481_18 : ~halts (TM_from_str "1RB0LC_1LA0RF_0LD0LB_0RE1LC_0RB---_1RB0RG_0RB1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LF_0RD0RB_0LE1RC_0LB---_1LB0LG_0LB1LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5481_19 : ~halts (TM_from_str "1RB0LC_1LA1LE_1RD0LC_0RE0RG_0LB1RF_0RD1RA_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1RE_1LD0RC_0LE0LG_0RB1LF_0LD1LA_1RD---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5481_20 : ~halts (TM_from_str "1RB0LC_1LA1LG_1LD0LB_0RE---_0RB0RF_1RG0RF_1LC1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1RG_1RD0RB_0LE---_0LB0LF_1LG0LF_1RC1LE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5481_21 : ~halts (TM_from_str "1RB0LC_1LA1RB_1LB1RD_0LE1RF_0RF0LD_0RG1RC_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LB_1RB1LD_0RE1LF_0LF0RD_0LG1LC_1RE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5481_22 : ~halts (TM_from_str "1RB0LC_1LA1RG_0LD0RF_1LE1LC_0RF0LC_---0RB_0LG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LG_0RD0LF_1RE1RC_0LF0RC_---0LB_0RG0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5481_23 : ~halts (TM_from_str "1RB0LC_1LA1RG_0RD1LD_1LE0LA_1LF---_1LG0RF_1RB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LG_0LD1RD_1RE0RA_1RF---_1RG0LF_1LB0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5481_24 : ~halts (TM_from_str "1RB0LC_1LC---_0RG1LD_1RE0LF_0LA0RD_0RB0LA_1RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC---_0LG1RD_1LE0RF_0RA0LD_0LB0RA_1LA1LG") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
