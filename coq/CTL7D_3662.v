(* CTL7D_3662.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3662) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3662_00 : ~halts (TM_from_str "1RB0LG_1RC0RA_1RD---_0RE1RF_1RF1LG_1LG0LF_1LA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LA_1LD---_0LE1LF_1LF1RG_1RG0RF_1RA1RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3662_01 : ~halts (TM_from_str "1RB0LG_1RC0RA_1RD0RG_1RE0LF_0LF---_1LC1LG_1LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LA_1LD0LG_1LE0RF_0RF---_1RC1RG_1RA0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3662_02 : ~halts (TM_from_str "1RB0LG_1RC1RB_0LD0RA_1LG1LE_---1LF_0LA1LD_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LB_0RD0LA_1RG1RE_---1RF_0RA1RD_1RA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3662_03 : ~halts (TM_from_str "1RB0LG_1RC1RB_0LD0RA_1RB1LE_---1LF_0LA0LD_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LB_0RD0LA_1LB1RE_---1RF_0RA0RD_1RA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3662_04 : ~halts (TM_from_str "1RB0LG_1RC1RE_0LD---_0RA1LB_1LD0RF_1LG0LD_1LA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LE_0RD---_0LA1RB_1RD0LF_1RG0RD_1RA0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3662_05 : ~halts (TM_from_str "1RB0RA_0LC0LB_0RG1LD_1LE1LF_1RD1RC_0LE1LB_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0RB_0LG1RD_1RE1RF_1LD1LC_0RE1RB_1LA---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3662_06 : ~halts (TM_from_str "1RB0RA_0LC0LE_0RF0LD_0LE0RA_1RC1LG_1RD---_1LG1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0RE_0LF0RD_0RE0LA_1LC1RG_1LD---_1RG1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3662_07 : ~halts (TM_from_str "1RB0RA_0LC0LF_1RC1LD_1LE0RA_0LB0LC_---1LG_1LG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0RF_1LC1RD_1RE0LA_0RB0RC_---1RG_1RG0LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3662_08 : ~halts (TM_from_str "1RB0RA_0LC0RG_0LD1LD_1LE0LA_1RF0LD_1RC0RE_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0LG_0RD1RD_1RE0RA_1LF0RD_1LC0LE_1LE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3662_09 : ~halts (TM_from_str "1RB0RA_0RC0LF_1LD1RA_1LE1LG_0RC0LD_1LD0LD_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC0RF_1RD1LA_1RE1RG_0LC0RD_1RD0RD_0RB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3662_10 : ~halts (TM_from_str "1RB0RA_0RC0RG_1LD1LE_0LC0RA_1LF---_1RD0LF_1RD0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC0LG_1RD1RE_0RC0LA_1RF---_1LD0RF_1LD0LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3662_11 : ~halts (TM_from_str "1RB0RA_0RC1RG_1LD1RD_0LE0RC_1RF0LC_0LA0LE_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC1LG_1RD1LD_0RE0LC_1LF0RC_0RA0RE_0LE---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3662_12 : ~halts (TM_from_str "1RB0RA_1LC0RA_0RF0LD_1LE0LG_0LC1RC_1LB1LA_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0LA_0LF0RD_1RE0RG_0RC1LC_1RB1RA_0LE---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3662_13 : ~halts (TM_from_str "1RB0RA_1LC0RA_0RF0LD_1LE0LG_0LC1RC_1LB1LA_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0LA_0LF0RD_1RE0RG_0RC1LC_1RB1RA_0LF---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3662_14 : ~halts (TM_from_str "1RB0RA_1LC0RD_1LG1LA_1RA0LE_1LF---_1LD0LG_0LF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0LD_1RG1RA_1LA0RE_1RF---_1RD0RG_0RF0RC") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3662_15 : ~halts (TM_from_str "1RB0RA_1LC1LB_0LB1LD_1LE0LB_1RF1RE_---0RG_1RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1RB_0RB1RD_1RE0RB_1LF1LE_---0LG_1LA1LG") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3662_16 : ~halts (TM_from_str "1RB0RA_1LC1RA_1LA0LD_1LE1RB_1LF0LC_1LB0LG_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LA_1RA0RD_1RE1LB_1RF0RC_1RB0RG_---1RD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3662_17 : ~halts (TM_from_str "1RB0RA_1LC1RA_1RD0LC_1LE0RB_0LB0LF_1LG0LE_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LA_1LD0RC_1RE0LB_0RB0RF_1RG0RE_0LD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3662_18 : ~halts (TM_from_str "1RB0RA_1LC1RE_0LD0LC_1RD0RB_1RG0RF_1LB1RF_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LE_0RD0RC_1LD0LB_1LG0LF_1RB1LF_1RA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3662_19 : ~halts (TM_from_str "1RB0RA_1LC1RF_1RD0LC_1LE0RB_1LC0LE_1RG0LF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LF_1LD0RC_1RE0LB_1RC0RE_1LG0RF_1LA---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3662_20 : ~halts (TM_from_str "1RB0RA_1RC0LF_1RD1RG_1LE0LD_1LF1LD_1RA1RF_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC0RF_1LD1LG_1RE0RD_1RF1RD_1LA1LF_---1RA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3662_21 : ~halts (TM_from_str "1RB0RA_1RC0RE_1LC0LD_1LE1LD_1RA0RF_0LF0LG_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC0LE_1RC0RD_1RE1RD_1LA0LF_0RF0RG_1LC---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3662_22 : ~halts (TM_from_str "1RB0RA_1RC0RF_1LD---_0LC1LE_1LG1LF_0LE1RA_1RE1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC0LF_1RD---_0RC1RE_1RG1RF_0RE1LA_1LE1RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3662_23 : ~halts (TM_from_str "1RB0RA_1RC0RG_1LD1LD_1LE0LC_1RF0LD_0LA0RE_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC0LG_1RD1RD_1RE0RC_1LF0RD_0RA0LE_1LE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3662_24 : ~halts (TM_from_str "1RB0RA_1RC1LB_0RD0RG_1LE1RF_1LF1LE_1RA0LE_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC1RB_0LD0LG_1RE1LF_1RF1RE_1LA0RE_---0RB") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
