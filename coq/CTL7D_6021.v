(* CTL7D_6021.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6021) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6021_00 : ~halts (TM_from_str "1RB1LF_1RC0RC_0LD0RA_0LB1LE_1LA0LD_1LG0LB_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LC_0RD0LA_0RB1RE_1RA0RD_1RG0RB_0LB---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6021_01 : ~halts (TM_from_str "1RB1LF_1RC0RE_1RD1RA_1LE---_0LF1LE_0RB0LG_0LD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LE_1LD1LA_1RE---_0RF1RE_0LB0RG_0RD1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6021_02 : ~halts (TM_from_str "1RB1LG_0RC0RD_1LC1LA_1LE0RB_0LE0RF_0RA---_0LG0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0LD_1RC1RA_1RE0LB_0RE0LF_0LA---_0RG0RF") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6021_03 : ~halts (TM_from_str "1RB1LG_1LC0LE_1RC1LD_1LB1LA_0LB0RF_0RA1RE_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0RE_1LC1RD_1RB1RA_0RB0LF_0LA1LE_1LF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6021_04 : ~halts (TM_from_str "1RB1LG_1LC0RA_0RG0LD_0RE1LD_0LF1RC_1LG---_1RE1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LA_0LG0RD_0LE1RD_0RF1LC_1RG---_1LE1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6021_05 : ~halts (TM_from_str "1RB1LG_1LC0RB_1RE0LD_1LE---_1LA0LF_0LC0RA_1LC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LB_1LE0RD_1RE---_1RA0RF_0RC0LA_1RC0LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6021_06 : ~halts (TM_from_str "1RB1LG_1LC0RG_1LF1LD_1RE---_1LB0RE_0LB1LG_1LA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LG_1RF1RD_1LE---_1RB0LE_0RB1RG_1RA1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6021_07 : ~halts (TM_from_str "1RB1LG_1LC1LB_0RG0LD_0RE0LC_1RF---_1RA1RF_1RD0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1RB_0LG0RD_0LE0RC_1LF---_1LA1LF_1LD0LF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6021_08 : ~halts (TM_from_str "1RB1LG_1LC1RB_0RE1LD_0LB0LA_---1RF_0RB0RF_1LF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LB_0LE1RD_0RB0RA_---1LF_0LB0LF_1RF0RC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6021_09 : ~halts (TM_from_str "1RB1LG_1LC1RE_0RB0LD_0RD1LE_1RF0LA_1LC0RB_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LE_0LB0RD_0LD1RE_1LF0RA_1RC0LB_0RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6021_10 : ~halts (TM_from_str "1RB1LG_1LC1RE_1LF0LD_1LE1RD_1LA0RF_0LA0RB_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LE_1RF0RD_1RE1LD_1RA0LF_0RA0LB_1RB---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6021_11 : ~halts (TM_from_str "1RB1LG_1RC0LE_1RD0RB_1RE0RB_1LF---_0RD1LG_0LA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0RE_1LD0LB_1LE0LB_1RF---_0LD1RG_0RA1RF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6021_12 : ~halts (TM_from_str "1RB1LG_1RC0LG_0RD1RB_1LE0RD_1LF---_0RA1LA_0RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0RG_0LD1LB_1RE0LD_1RF---_0LA1RA_0LB0RD") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6021_13 : ~halts (TM_from_str "1RB1LG_1RC0RE_1LD0RD_1LD0RB_1RF0RC_0LA---_0LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0LE_1RD0LD_1RD0LB_1LF0LC_0RA---_0RG1LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6021_14 : ~halts (TM_from_str "1RB1RA_0LC0RA_1LG1LD_1LE0LC_1LF1LC_1LG---_0RB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RC0LA_1RG1RD_1RE0RC_1RF1RC_1RG---_0LB0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6021_15 : ~halts (TM_from_str "1RB1RA_0LC0RF_0LG1LD_1LE0LD_0RA0RG_0LE0RD_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RC0LF_0RG1RD_1RE0RD_0LA0LG_0RE0LD_---1RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6021_16 : ~halts (TM_from_str "1RB1RA_0LC0RG_---1LD_0RD1LE_0LF0LB_0RA0LD_1RA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RC0LG_---1RD_0LD1RE_0RF0RB_0LA0RD_1LA1RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6021_17 : ~halts (TM_from_str "1RB1RA_1LC0LB_0LA1LD_0RA1LE_1LG0LF_1RD0LD_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0RB_0RA1RD_0LA1RE_1RG0RF_1LD0RD_---1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6021_18 : ~halts (TM_from_str "1RB1RA_1LC0LG_0RA0LD_0RE1LF_1LB1LE_1LD0LC_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0RG_0LA0RD_0LE1RF_1RB1RE_1RD0RC_---0LA") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6021_19 : ~halts (TM_from_str "1RB1RA_1LC0RA_0RB1LD_1LE0LG_0RF---_1LB1LC_1LC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LA_0LB1RD_1RE0RG_0LF---_1RB1RC_1RC0RF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6021_20 : ~halts (TM_from_str "1RB1RA_1LC0RB_1LF0LD_1LE0RA_1RE0RA_0LC1LG_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LB_1RF0RD_1RE0LA_1LE0LA_0RC1RG_1LC---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6021_21 : ~halts (TM_from_str "1RB1RA_1LC0RC_0RA0RD_1LE1RD_1RG1LF_1LB0LE_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LC_0LA0LD_1RE1LD_1LG1RF_1RB0RE_1LD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6021_22 : ~halts (TM_from_str "1RB1RA_1LC0RD_---1LD_0LE1LE_0RA0LF_0LG0LD_1RG1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LD_---1RD_0RE1RE_0LA0RF_0RG0RD_1LG1RB") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6021_23 : ~halts (TM_from_str "1RB1RA_1LC1LA_1RF0LD_0LE1LG_0LC0RC_0RA---_1LD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1RA_1LF0RD_0RE1RG_0RC0LC_0LA---_1RD0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6021_24 : ~halts (TM_from_str "1RB1RA_1LC1LF_0LE0LD_0RB0LC_0RA0LG_0LF0RA_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1RF_0RE0RD_0LB0RC_0LA0RG_0RF0LA_---1LF") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
