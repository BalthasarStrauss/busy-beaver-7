(* CTL7D_2764.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2764) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2764_00 : ~halts (TM_from_str "1RB1RC_1LA1LE_0RB1LD_---0RE_0RA1LF_0LG0RG_1RE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1RE_0LB1RD_---0LE_0LA1RF_0RG0LG_1LE0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2764_01 : ~halts (TM_from_str "1RB1RC_1LC---_1RG0LD_0LE1LF_1RE0LF_1LC1RG_0RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC---_1LG0RD_0RE1RF_1LE0RF_1RC1LG_0LA0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2764_02 : ~halts (TM_from_str "1RB1RC_1LC0LF_0LE0LD_0LB0LA_1RD1LC_0RG1RF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0RF_0RE0RD_0RB0RA_1LD1RC_0LG1LF_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2764_03 : ~halts (TM_from_str "1RB1RC_1LC1LG_0RF1LD_1LE1RF_0RA0RB_---1RE_1RB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1RG_0LF1RD_1RE1LF_0LA0LB_---1LE_1LB0RB") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2764_04 : ~halts (TM_from_str "1RB1RC_1LC1RE_1LF0LD_1RE0LE_0RB1LG_0LD0LA_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1LE_1RF0RD_1LE0RE_0LB1RG_0RD0RA_---0LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2764_05 : ~halts (TM_from_str "1RB1RC_1RC0RC_1LD1RA_1LF0LE_1LB1LD_0LG1LE_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0LC_1RD1LA_1RF0RE_1RB1RD_0RG1RE_1RB---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2764_06 : ~halts (TM_from_str "1RB1RC_1RC1RB_1LD0RF_1RA0LE_1LB0LD_1RA1RG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC1LB_1RD0LF_1LA0RE_1RB0RD_1LA1LG_0LE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2764_07 : ~halts (TM_from_str "1RB1RC_1RC1RE_1LD1RA_1LA0LD_1LF0RG_0LC0LF_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC1LE_1RD1LA_1RA0RD_1RF0LG_0RC0RF_0LC---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2764_08 : ~halts (TM_from_str "1RB1RD_0LC0LF_1LD1LB_1RE---_0RC0RA_1RD0LG_1RD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0RC0RF_1RD1RB_1LE---_0LC0LA_1LD0RG_1LD0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2764_09 : ~halts (TM_from_str "1RB1RD_0LC0RB_0RA1LD_1LE0LD_0RE0LF_1LG---_1RB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0RC0LB_0LA1RD_1RE0RD_0LE0RF_1RG---_1LB0RA") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2764_10 : ~halts (TM_from_str "1RB1RD_0LC1RF_1RA1LD_1LC0LE_1RF0RC_0LC1RG_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0RC1LF_1LA1RD_1RC0RE_1LF0LC_0RC1LG_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2764_11 : ~halts (TM_from_str "1RB1RD_0RC1LF_1LD0RB_0LE0LG_1RA1LA_0LA1LB_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC1RF_1RD0LB_0RE0RG_1LA1RA_0RA1RB_---1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2764_12 : ~halts (TM_from_str "1RB1RD_1LC0LC_1RD1LB_0RG1RE_---0RF_1LF1RA_1RB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RC_1LD1RB_0LG1LE_---0LF_1RF1LA_1LB1LG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2764_13 : ~halts (TM_from_str "1RB1RD_1LC0RA_0LE1LD_1RB1LC_0LA0LF_1RB0LG_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LA_0RE1RD_1LB1RC_0RA0RF_1LB0RG_---0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2764_14 : ~halts (TM_from_str "1RB1RD_1LC0RA_0RC1LA_1LE0RF_0LB1LF_0RG0LB_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LA_0LC1RA_1RE0LF_0RB1RF_0LG0RB_---0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2764_15 : ~halts (TM_from_str "1RB1RD_1LC0RF_0LD0LC_1LE1RB_0LF1LD_0RA0LG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LF_0RD0RC_1RE1LB_0RF1RD_0LA0RG_0LE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2764_16 : ~halts (TM_from_str "1RB1RD_1LC1LF_---1RA_1LE1RG_0LA1LB_1LE0LE_0RD1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RF_---1LA_1RE1LG_0RA1RB_1RE0RE_0LD1LD") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2764_17 : ~halts (TM_from_str "1RB1RD_1LC1RG_1LF0LD_0LE---_0RE1LF_0LG0LC_0RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LG_1RF0RD_0RE---_0LE1RF_0RG0RC_0LA0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2764_18 : ~halts (TM_from_str "1RB1RD_1RC0LE_0LA0LD_1LE1RG_1RF1LB_0RC0RA_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RE_0RA0RD_1RE1LG_1LF1RB_0LC0LA_1LF---") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2764_19 : ~halts (TM_from_str "1RB1RD_1RC0RC_0LA1RB_1LE1LF_1RG0LD_1LD0LE_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0LC_0RA1LB_1RE1RF_1LG0RD_1RD0RE_---1RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2764_20 : ~halts (TM_from_str "1RB1RD_1RC0RG_1LA0RD_1LA0LE_1LD1LF_0LE1LE_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0LG_1RA0LD_1RA0RE_1RD1RF_0RE1RE_---1LB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2764_21 : ~halts (TM_from_str "1RB1RE_0LC0RA_1LF0LD_1LA1LG_0RA0RB_1RF1LC_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC0LA_1RF0RD_1RA1RG_0LA0LB_1LF1RC_1LF---") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2764_22 : ~halts (TM_from_str "1RB1RE_0LC0RD_1LG0RD_1LE1RA_1LF1RB_1LC0LE_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC0LD_1RG0LD_1RE1LA_1RF1LB_1RC0RE_0LC---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2764_23 : ~halts (TM_from_str "1RB1RE_0LC1LB_---1LD_1RE0LG_1RF0RD_1RA0RF_1RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC1RB_---1RD_1LE0RG_1LF0LD_1LA0LF_1LB0RD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2764_24 : ~halts (TM_from_str "1RB1RE_0LC1LB_1LE0LD_1RE1LF_1RA1LG_---0RB_1RD0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC1RB_1RE0RD_1LE1RF_1LA1RG_---0LB_1LD0LF") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
