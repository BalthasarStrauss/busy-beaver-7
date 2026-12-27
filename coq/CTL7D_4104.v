(* CTL7D_4104.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4104) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4104_00 : ~halts (TM_from_str "1RB1LG_1RC1LF_0RD0RE_1LB---_1LA0RG_1LA1RF_1LB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1RF_0LD0LE_1RB---_1RA0LG_1RA1LF_1RB0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4104_01 : ~halts (TM_from_str "1RB1LG_1RC1RA_0LD1LC_1LA0LE_---1LF_1LA0RC_0LF0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1LA_0RD1RC_1RA0RE_---1RF_1RA0LC_0RF0LF") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4104_02 : ~halts (TM_from_str "1RB1LG_1RC1RA_0RD0LD_1LE0RF_1LF1LG_1RA0LF_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1LA_0LD0RD_1RE0LF_1RF1RG_1LA0RF_---0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4104_03 : ~halts (TM_from_str "1RB1LG_1RC1RD_0LB---_0RE0LA_1LF0RA_1LA0RE_1RE0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1LD_0RB---_0LE0RA_1RF0LA_1RA0LE_1LE0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4104_04 : ~halts (TM_from_str "1RB1LG_1RC1RE_1LD0LF_0LA1LE_0LD0LC_1LC0RA_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1LE_1RD0RF_0RA1RE_0RD0RC_1RC0LA_0RF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4104_05 : ~halts (TM_from_str "1RB1RA_0LC0RA_1RA0LD_1LE1RE_1LC1LF_---1LG_0LC1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RC0LA_1LA0RD_1RE1LE_1RC1RF_---1RG_0RC1LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4104_06 : ~halts (TM_from_str "1RB1RA_0LC0RD_0RA1LD_1RE1LF_---1LA_1RG1LG_0LC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RC0LD_0LA1RD_1LE1RF_---1RA_1LG1RG_0RC0RF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4104_07 : ~halts (TM_from_str "1RB1RA_0LC0RF_---0LD_0RE1LE_0LF0LC_1RA0LG_1LF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RC0LF_---0RD_0LE1RE_0RF0RC_1LA0RG_1RF1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4104_08 : ~halts (TM_from_str "1RB1RA_0LC1LA_---1LD_1RA1LE_1RG0LF_1LE1LG_0LB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RC1RA_---1RD_1LA1RE_1LG0RF_1RE1RG_0RB0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4104_09 : ~halts (TM_from_str "1RB1RA_0LC1RE_1LA1LD_1LC0LF_1RA0RB_0LG0LC_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RC1LE_1RA1RD_1RC0RF_1LA0LB_0RG0RC_1LC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4104_10 : ~halts (TM_from_str "1RB1RA_0RC0LB_1RD1LE_1LC1RD_1LF0RA_0LG1LB_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0RB_1LD1RE_1RC1LD_1RF0LA_0RG1RB_0LC---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4104_11 : ~halts (TM_from_str "1RB1RA_0RC0RA_1LD1LG_1LE1LF_1RB0LD_0LC0LE_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0LA_1RD1RG_1RE1RF_1LB0RD_0RC0RE_0RF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4104_12 : ~halts (TM_from_str "1RB1RA_0RC0RG_1RD0LF_0RE1LA_1LF---_1LC0LC_1LF0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0LG_1LD0RF_0LE1RA_1RF---_1RC0RC_1RF0LG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4104_13 : ~halts (TM_from_str "1RB1RA_0RC1RA_1RD1RF_1LE0RG_1LF0LE_1RD0LF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC1LA_1LD1LF_1RE0LG_1RF0RE_1LD0RF_1LA---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4104_14 : ~halts (TM_from_str "1RB1RA_0RC1RB_1RD0LE_1LC1LA_1LF0RG_0RG0LF_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC1LB_1LD0RE_1RC1RA_1RF0LG_0LG0RF_1RD---") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4104_15 : ~halts (TM_from_str "1RB1RA_1LC0LB_0RA1LD_1LB1LE_1LB0RF_1RB1RG_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0RB_0LA1RD_1RB1RE_1RB0LF_1LB1LG_---1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4104_16 : ~halts (TM_from_str "1RB1RA_1LC0LG_---1LD_1LE1LB_1RF0LE_1RF0RA_0RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0RG_---1RD_1RE1RB_1LF0RE_1LF0LA_0LA0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4104_17 : ~halts (TM_from_str "1RB1RA_1LC0RA_---0LD_1LE0LA_1LF0RC_1RB0LG_1RF0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LA_---0RD_1RE0RA_1RF0LC_1LB0RG_1LF0RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4104_18 : ~halts (TM_from_str "1RB1RA_1LC0RB_0RF0LD_1LE1LF_0RA---_1LB0LG_1RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LB_0LF0RD_1RE1RF_0LA---_1RB0RG_1LA0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4104_19 : ~halts (TM_from_str "1RB1RA_1LC0RC_1RG0LD_0RE0LC_0RF---_0LB0LF_1RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LC_1LG0RD_0LE0RC_0LF---_0RB0RF_1LA1LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4104_20 : ~halts (TM_from_str "1RB1RA_1LC0RE_---1LD_1RB0LG_1RA0LF_1LE1LF_0LD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LE_---1RD_1LB0RG_1LA0RF_1RE1RF_0RD0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4104_21 : ~halts (TM_from_str "1RB1RA_1LC0RE_0LD1LB_1RE---_1RA1LF_0LE0LG_1RG0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LE_0RD1RB_1LE---_1LA1RF_0RE0RG_1LG0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4104_22 : ~halts (TM_from_str "1RB1RA_1LC0RE_0RF1LD_1LE1LG_1LB1RG_---1RA_1RF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LE_0LF1RD_1RE1RG_1RB1LG_---1LA_1LF0RD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4104_23 : ~halts (TM_from_str "1RB1RA_1LC0RE_1LD0LC_0LE0LG_1RF---_1RB0RA_1LC1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LE_1RD0RC_0RE0RG_1LF---_1LB0LA_1RC1RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4104_24 : ~halts (TM_from_str "1RB1RA_1LC0RE_1RD0LD_1RA0LC_1RF0RG_1RA0LA_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LE_1LD0RD_1LA0RC_1LF0LG_1LA0RA_0RE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
