(* CTL7D_603.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 603) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_603_00 : ~halts (TM_from_str "1RB0LC_1LA0RF_0RD0LA_1LE---_1LA1LF_1RC1RG_0RE0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LF_0LD0RA_1RE---_1RA1RF_1LC1LG_0LE0LF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_603_01 : ~halts (TM_from_str "1RB0LC_1LA0RF_1LD1LA_1LE0LB_0LB0LG_0RC1RC_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LF_1RD1RA_1RE0RB_0RB0RG_0LC1LC_0RD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_603_02 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LA0LG_1RE1RF_1RB1RF_0RA---_1RG1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LD_1RA0RG_1LE1LF_1LB1LF_0LA---_1LG1RC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_603_03 : ~halts (TM_from_str "1RB0LC_1LA1RE_1RD0LA_1RB0RG_0RF0RC_1RD1RB_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LE_1LD0RA_1LB0LG_0LF0LC_1LD1LB_0RF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_603_04 : ~halts (TM_from_str "1RB0LC_1LA1RE_1RD0LA_1RB0RG_1LB0RF_1RD1RB_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LE_1LD0RA_1LB0LG_1RB0LF_1LD1LB_0RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_603_05 : ~halts (TM_from_str "1RB0LC_1LA1RE_1RD0LA_1RB1RA_0RF1RG_1RD1RB_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LE_1LD0RA_1LB1LA_0LF1LG_1LD1LB_1LC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_603_06 : ~halts (TM_from_str "1RB0LC_1LA1RF_1LD1LC_1RE0LD_1RE0RB_0RG1RA_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LF_1RD1RC_1LE0RD_1LE0LB_0LG1LA_---1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_603_07 : ~halts (TM_from_str "1RB0LC_1LA1RF_1RD0LA_0RE1RA_1LC1RD_0RG---_1RC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LF_1LD0RA_0LE1LA_1RC1LD_0LG---_1LC1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_603_08 : ~halts (TM_from_str "1RB0LC_1LA1RG_1RD1LC_1RE0LF_---1RF_1RA1RB_0LG0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LG_1LD1RC_1LE0RF_---1LF_1LA1LB_0RG0LD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_603_09 : ~halts (TM_from_str "1RB0LC_1LC---_0RG1LD_0LE0LA_0RF1LG_0RG1RF_1LB1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC---_0LG1RD_0RE0RA_0LF1RG_0LG1LF_1RB1RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_603_10 : ~halts (TM_from_str "1RB0LC_1LC0RA_0LE0LD_1LA0LD_1RE0RF_1RG---_1RA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LA_0RE0RD_1RA0RD_1LE0LF_1LG---_1LA1RB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_603_11 : ~halts (TM_from_str "1RB0LC_1LC0RB_0LD1LA_0LE0LC_0RG1RF_0RA---_1RE1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LB_0RD1RA_0RE0RC_0LG1LF_0LA---_1LE1LF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_603_12 : ~halts (TM_from_str "1RB0LC_1LC0RD_1LG0LD_1LE1LA_0RF---_---0RB_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LD_1RG0RD_1RE1RA_0LF---_---0LB_1RA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_603_13 : ~halts (TM_from_str "1RB0LC_1LC0RE_1LF1LD_1RE---_0RB0RA_1LA0LG_0LC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LE_1RF1RD_1LE---_0LB0LA_1RA0RG_0RC0RF") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_603_14 : ~halts (TM_from_str "1RB0LC_1LC0RE_1RB1LD_1LC0LB_1LB1RF_---0RG_1RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LE_1LB1RD_1RC0RB_1RB1LF_---0LG_1LA1LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_603_15 : ~halts (TM_from_str "1RB0LC_1LC0RF_1LG0LD_0LE1LA_0RF---_0RB1LA_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LF_1RG0RD_0RE1RA_0LF---_0LB1RA_1RA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_603_16 : ~halts (TM_from_str "1RB0LC_1LC0RG_1RD1LB_0LC0RE_---1RF_0RB1RG_0RA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LG_1LD1RB_0RC0LE_---1LF_0LB1LG_0LA1RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_603_17 : ~halts (TM_from_str "1RB0LC_1LC1LD_1RB1LA_1LE1RE_1LC1RF_0RG0RD_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1RD_1LB1RA_1RE1LE_1RC1LF_0LG0LD_---0LB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_603_18 : ~halts (TM_from_str "1RB0LC_1LC1RD_0RA1LB_0RF0LE_1LD0LD_1RE1RG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LD_0LA1RB_0LF0RE_1RD0RD_1LE1LG_0LC---") (CPS_LRU_FAR 20000 10000 2 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_603_19 : ~halts (TM_from_str "1RB0LC_1LC1RE_1LD1LC_1LA1RD_---1LF_1LG0RG_0RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LE_1RD1RC_1RA1LD_---1RF_1RG0LG_0LA1LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_603_20 : ~halts (TM_from_str "1RB0LC_1LC1RF_0RE0LD_1LE1LA_1RC0RG_0RA1RA_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LF_0LE0RD_1RE1RA_1LC0LG_0LA1LA_---1RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_603_21 : ~halts (TM_from_str "1RB0LC_1LC1RF_1LD0RD_1LE1LC_1LA0LA_---0RG_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LF_1RD0LD_1RE1RC_1RA0RA_---0LG_0LA1LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_603_22 : ~halts (TM_from_str "1RB0LC_1LC1RF_1RA1LD_1LE0RF_0RD0LF_0RG1LA_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LF_1LA1RD_1RE0LF_0LD0RF_0LG1RA_---1LB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_603_23 : ~halts (TM_from_str "1RB0LC_1RC0LB_1RD0RG_1RE0RE_1LF1RA_---1LB_1RE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0RB_1LD0LG_1LE0LE_1RF1LA_---1RB_1LE1LG") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_603_24 : ~halts (TM_from_str "1RB0LC_1RC0RA_1LD0RA_---0LE_1LA0LF_1LE1LG_1RF1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LA_1RD0LA_---0RE_1RA0RF_1RE1RG_1LF1RF") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
