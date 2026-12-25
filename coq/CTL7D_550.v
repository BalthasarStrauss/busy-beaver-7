(* CTL7D_550.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 550) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_550_00 : ~halts (TM_from_str "1RB0LF_1RC0RB_1LD0RB_1LE0LD_1LF0LG_1LA1RD_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LB_1RD0LB_1RE0RD_1RF0RG_1RA1LD_1RF---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_550_01 : ~halts (TM_from_str "1RB0LF_1RC0RC_1RD0RB_1LE1LF_0LG0LD_1RA0LF_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LC_1LD0LB_1RE1RF_0RG0RD_1LA0RF_---0RF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_550_02 : ~halts (TM_from_str "1RB0LF_1RC0RD_1RD0LG_1LE1RA_1LA0LE_1LE1LC_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LD_1LD0RG_1RE1LA_1RA0RE_1RE1RC_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_550_03 : ~halts (TM_from_str "1RB0LF_1RC0RE_0RD0LG_1LA0RA_1LE1RA_---1LG_1RB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LE_0LD0RG_1RA0LA_1RE1LA_---1RG_1LB0RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_550_04 : ~halts (TM_from_str "1RB0LF_1RC0RE_1RD1RG_1RE1RB_1LF1RB_0LA0LB_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LE_1LD1LG_1LE1LB_1RF1LB_0RA0RB_0RF---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_550_05 : ~halts (TM_from_str "1RB0LF_1RC1LA_1RD0LG_1RE0RE_1LF0RE_0LB1LB_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1RA_1LD0RG_1LE0LE_1RF0LE_0RB1RB_---0RC") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_550_06 : ~halts (TM_from_str "1RB0LF_1RC1LB_1LD0RB_1RE0LD_0LF---_1LA1LG_1LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1RB_1RD0LB_1LE0RD_0RF---_1RA1RG_1RA0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_550_07 : ~halts (TM_from_str "1RB0LF_1RC1LG_1RD---_1RE0RG_1LA0RC_1RA1LA_1RD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1RG_1LD---_1LE0LG_1RA0LC_1LA1RA_1LD0RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_550_08 : ~halts (TM_from_str "1RB0LF_1RC1RB_1LD0RG_1RE1LE_---1LA_1LA1LG_0RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LB_1RD0LG_1LE1RE_---1RA_1RA1RG_0LA1LD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_550_09 : ~halts (TM_from_str "1RB0LF_1RC1RD_0LB---_0RE0RG_1LF1RA_0LG0RF_1LA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LD_0RB---_0LE0LG_1RF1LA_0RG0LF_1RA0LE") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_550_10 : ~halts (TM_from_str "1RB0LG_0LC0LA_1RC1RD_0RE---_1RF1RA_1LF0LE_1LE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0RA_1LC1LD_0LE---_1LF1LA_1RF0RE_1RE0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_550_11 : ~halts (TM_from_str "1RB0LG_0LC0RE_1LF1LD_1RE---_1RB0RC_0LA1LF_1RD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0LE_1RF1RD_1LE---_1LB0LC_0RA1RF_1LD0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_550_12 : ~halts (TM_from_str "1RB0LG_0LC1LD_---1RD_0RE0LA_1LF1RB_1LA1LB_0RF1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC1RD_---1LD_0LE0RA_1RF1LB_1RA1RB_0LF1RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_550_13 : ~halts (TM_from_str "1RB0LG_0LC1LE_1RD1LC_1LB0RC_1LF1RE_---0LA_1RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC1RE_1LD1RC_1RB0LC_1RF1LE_---0RA_1LB0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_550_14 : ~halts (TM_from_str "1RB0LG_0RC---_1RD1LF_1RE1LA_1LC0LF_0RE0RG_1RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC---_1LD1RF_1LE1RA_1RC0RF_0LE0LG_1LD0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_550_15 : ~halts (TM_from_str "1RB0LG_0RC0RA_0LD1LG_1LE1RF_0LF0LF_0RB---_1LA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LA_0RD1RG_1RE1LF_0RF0RF_0LB---_1RA1RC") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_550_16 : ~halts (TM_from_str "1RB0LG_0RC0RA_1RD1LG_1RE0RF_0LF---_1RA1LF_1RF1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LA_1LD1RG_1LE0LF_0RF---_1LA1RF_1LF1RC") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_550_17 : ~halts (TM_from_str "1RB0LG_0RC0RB_0LD0LF_0LE---_1LG1RF_1LF1LE_0RA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LB_0RD0RF_0RE---_1RG1LF_1RF1RE_0LA1RC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_550_18 : ~halts (TM_from_str "1RB0LG_0RC0RG_1LD---_1LE0RC_1LF0LD_1RG0LF_0RE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LG_1RD---_1RE0LC_1RF0RD_1LG0RF_0LE0LA") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_550_19 : ~halts (TM_from_str "1RB0LG_0RC1RB_1RD1RE_1LE1LB_---1LF_1LA0LG_1RC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LB_1LD1LE_1RE1RB_---1RF_1RA0RG_1LC0RF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_550_20 : ~halts (TM_from_str "1RB0LG_0RC1RE_1RD0LA_1LB1LG_---1RF_1LD0RA_0LD1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LE_1LD0RA_1RB1RG_---1LF_1RD0LA_0RD1RD") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_550_21 : ~halts (TM_from_str "1RB0LG_1LC---_1LF0LD_1RE0RD_1RC1LA_1RE1LF_1RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC---_1RF0RD_1LE0LD_1LC1RA_1LE1RF_1LE0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_550_22 : ~halts (TM_from_str "1RB0LG_1LC0LC_1RF0LD_0LE0RD_1LB0LA_1LD1RF_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0RC_1LF0RD_0RE0LD_1RB0RA_1RD1LF_1RD---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_550_23 : ~halts (TM_from_str "1RB0LG_1LC0LF_1LD0LC_1RE0LB_0RF0RD_0LA0RA_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0RF_1RD0RC_1LE0RB_0LF0LD_0RA0LA_1LB---") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_550_24 : ~halts (TM_from_str "1RB0LG_1LC0RB_0LE1LD_1LA---_0RA1LF_0LC0LF_0RG0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LB_0RE1RD_1RA---_0LA1RF_0RC0RF_0LG0RF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
