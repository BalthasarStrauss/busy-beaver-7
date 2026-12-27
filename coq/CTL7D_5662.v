(* CTL7D_5662.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5662) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5662_00 : ~halts (TM_from_str "1RB0LD_0LC1RE_1LC1RD_1LA1LE_0RF0RA_1RD1RG_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC1LE_1RC1LD_1RA1RE_0LF0LA_1LD1LG_0LB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5662_01 : ~halts (TM_from_str "1RB0LD_0LC1RE_1LE1RD_1LA1LE_0RF0RA_1RD1RG_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC1LE_1RE1LD_1RA1RE_0LF0LA_1LD1LG_0LB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5662_02 : ~halts (TM_from_str "1RB0LD_0RC---_1LD0RG_1LE0RC_0LF0RA_0RB1LG_0LA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC---_1RD0LG_1RE0LC_0RF0LA_0LB1RG_0RA1RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5662_03 : ~halts (TM_from_str "1RB0LD_0RC---_1LD1RA_0RE1LG_0RE1LF_0LA0LG_1RD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC---_1RD1LA_0LE1RG_0LE1RF_0RA0RG_1LD0RF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5662_04 : ~halts (TM_from_str "1RB0LD_0RC0RC_0RD1RC_1LE1LF_1RD0RG_1LD1LA_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LC_0LD1LC_1RE1RF_1LD0LG_1RD1RA_---0LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5662_05 : ~halts (TM_from_str "1RB0LD_0RC0RC_1LD1RC_1LE1LF_1RC1LB_0LG1LA_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LC_1RD1LC_1RE1RF_1LC1RB_0RG1RA_---0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5662_06 : ~halts (TM_from_str "1RB0LD_0RC1RC_1LD0RG_1LE1LG_---0LF_0RF1RD_1RC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LC_1RD0LG_1RE1RG_---0RF_0LF1LD_1LC1RA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5662_07 : ~halts (TM_from_str "1RB0LD_1LC0RF_1LG1LD_1LE0LF_1RB0RE_0RB1LA_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LF_1RG1RD_1RE0RF_1LB0LE_0LB1RA_1RA---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5662_08 : ~halts (TM_from_str "1RB0LD_1LC1RG_1RD1LB_---1LE_0LA1LF_1RB0LE_1LA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1LG_1LD1RB_---1RE_0RA1RF_1LB0RE_1RA0LG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5662_09 : ~halts (TM_from_str "1RB0LD_1RC0LB_1LA0RE_0RF1LB_0LA1RF_0RG---_1LB1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0RB_1RA0LE_0LF1RB_0RA1LF_0LG---_1RB1LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5662_10 : ~halts (TM_from_str "1RB0LD_1RC0LE_0LD---_1LE1LD_0RF0LB_0RA0RG_1RF1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0RE_0RD---_1RE1RD_0LF0RB_0LA0LG_1LF1LG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5662_11 : ~halts (TM_from_str "1RB0LD_1RC0RA_1LA0RB_1LF1LE_0RA---_1RB0LG_0LA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LA_1RA0LB_1RF1RE_0LA---_1LB0RG_0RA1RC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5662_12 : ~halts (TM_from_str "1RB0LD_1RC0RE_1RD0RG_1LA0LD_0RF---_0LB0RA_0RD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LE_1LD0LG_1RA0RD_0LF---_0RB0LA_0LD0RE") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5662_13 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LA0RB_0RE1RE_0LE1RA_1LF0RG_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LF_1RA0LB_0LE1LE_0RE1LA_1RF0LG_---0LC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5662_14 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LD1RA_1LE0LA_0LF0RD_0RA0RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LG_1RD1LA_1RE0RA_0RF0LD_0LA0LG_0LA---") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5662_15 : ~halts (TM_from_str "1RB0LD_1RC1LE_1LA1RG_0LA0LC_---0RF_0LA0RG_0RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1RE_1RA1LG_0RA0RC_---0LF_0RA0LG_0LB0RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5662_16 : ~halts (TM_from_str "1RB0LD_1RC1RA_1LA0LG_0RA1LE_1LF1LD_0LA1LC_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LA_1RA0RG_0LA1RE_1RF1RD_0RA1RC_---0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5662_17 : ~halts (TM_from_str "1RB0LD_1RC1RF_0LA0RF_---1LE_0RF1LG_1LA1RA_1LC1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LF_0RA0LF_---1RE_0LF1RG_1RA1LA_1RC1RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5662_18 : ~halts (TM_from_str "1RB0LE_0LC0RA_1LF1RD_0RE---_0LF0RB_0RB0LG_1LA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC0LA_1RF1LD_0LE---_0RF0LB_0LB0RG_1RA1RC") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5662_19 : ~halts (TM_from_str "1RB0LE_0RC---_1LD0RG_0LA0RB_1LF1LD_0RD0LE_0LA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC---_1RD0LG_0RA0LB_1RF1RD_0LD0RE_0RA1LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5662_20 : ~halts (TM_from_str "1RB0LE_0RC0LD_1LD0RD_0LA0RF_1LA1LD_0RG0LC_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0RD_1RD0LD_0RA0LF_1RA1RD_0LG0RC_0LC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5662_21 : ~halts (TM_from_str "1RB0LE_0RC0RG_0LD1RF_1LE1RE_1RD0LA_1LC0RB_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LG_0RD1LF_1RE1LE_1LD0RA_1RC0LB_1LF---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5662_22 : ~halts (TM_from_str "1RB0LE_0RC0RG_1LD0RD_0LA1RF_1LF0LB_0RB0LE_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LG_1RD0LD_0RA1LF_1RF0RB_0LB0RE_0RF---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5662_23 : ~halts (TM_from_str "1RB0LE_0RC1LC_1LD0LA_0LE---_0RE1RF_1LB0RG_1RF1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1RC_1RD0RA_0RE---_0LE1LF_1RB0LG_1LF1RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5662_24 : ~halts (TM_from_str "1RB0LE_0RC1RA_1LD1LF_0LE0RC_0RA1LC_0RA1LG_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LA_1RD1RF_0RE0LC_0LA1RC_0LA1RG_---1RE") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
