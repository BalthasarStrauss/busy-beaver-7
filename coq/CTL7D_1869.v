(* CTL7D_1869.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1869) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1869_00 : ~halts (TM_from_str "1RB0LD_1RC0RA_1LD1RE_1LA0LA_0RF0RA_1LA1RG_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LA_1RD1LE_1RA0RA_0LF0LA_1RA1LG_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1869_01 : ~halts (TM_from_str "1RB0LD_1RC0RA_1LD1RE_1LA0LA_1RF---_0RG1RD_0RD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LA_1RD1LE_1RA0RA_1LF---_0LG1LD_0LD1RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1869_02 : ~halts (TM_from_str "1RB0LD_1RC0RA_1RD1LF_1LA0LE_0LG1LD_0RB1LF_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LA_1LD1RF_1RA0RE_0RG1RD_0LB1RF_---1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1869_03 : ~halts (TM_from_str "1RB0LD_1RC0RA_1RD1RG_1LE0RF_0LF0LE_1LA0RD_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LA_1LD1LG_1RE0LF_0RF0RE_1RA0LD_1LD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1869_04 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA0RA_0RF1LE_1LF0LG_0LC1RD_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LB_1RA0LA_0LF1RE_1RF0RG_0RC1LD_0RD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1869_05 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA1RE_1LA0LD_1LF---_1RG1RF_0RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LB_1RA1LE_1RA0RD_1RF---_1LG1LF_0LA1RG") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1869_06 : ~halts (TM_from_str "1RB0LD_1RC0RB_1RD0RE_1LA0LD_1RB1RF_0RE1RG_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LB_1LD0LE_1RA0RD_1LB1LF_0LE1LG_1LF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1869_07 : ~halts (TM_from_str "1RB0LD_1RC0RC_1LD1RA_0LE1LC_1RA0LF_---0LG_1LE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LC_1RD1LA_0RE1RC_1LA0RF_---0RG_1RE1LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1869_08 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LD1RC_1LF1LE_1RC1LA_1RD1LG_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LE_1RD1LC_1RF1RE_1LC1RA_1LD1RG_---1RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1869_09 : ~halts (TM_from_str "1RB0LD_1RC0RF_0RD0RG_1LE0RB_0LF0LA_1LA1LE_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LF_0LD0LG_1RE0LB_0RF0RA_1RA1RE_0LD---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1869_10 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LA1LG_0LC0LE_1RC0LC_0RA---_0RE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LF_1RA1RG_0RC0RE_1LC0RC_0LA---_0LE0RB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1869_11 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LD0LE_1LA0LC_0LB0RE_1RA1RG_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LF_1RD0RE_1RA0RC_0RB0LE_1LA1LG_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1869_12 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LD1RA_1LA1LE_0RA0LA_1RD1RG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LF_1RD1LA_1RA1RE_0LA0RA_1LD1LG_0RC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1869_13 : ~halts (TM_from_str "1RB0LD_1RC0RF_1RD0LE_1LE1LA_1RG1RB_1LE0RE_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LF_1LD0RE_1RE1RA_1LG1LB_1RE0LE_---1RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1869_14 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LA1RA_0LF0LE_1RE1LD_1LC---_0RA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LG_1RA1LA_0RF0RE_1LE1RD_1RC---_0LA0LG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1869_15 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LD0RE_1RF1LE_0LF1RF_0RB0LA_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LG_1RD0LE_1LF1RE_0RF1LF_0LB0RA_---1LA") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1869_16 : ~halts (TM_from_str "1RB0LD_1RC1LA_1LA1RG_1LE1RD_1RF0LC_0RA1RE_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1RA_1RA1LG_1RE1LD_1LF0RC_0LA1LE_0LE---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1869_17 : ~halts (TM_from_str "1RB0LD_1RC1LB_1RD0RD_1LE1RB_1LF0LE_1LA0LG_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1RB_1LD0LD_1RE1LB_1RF0RE_1RA0RG_---1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1869_18 : ~halts (TM_from_str "1RB0LD_1RC1RA_0LA0RB_1RA1LE_0LF1LD_0RF0RG_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LA_0RA0LB_1LA1RE_0RF1RD_0LF0LG_1RC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1869_19 : ~halts (TM_from_str "1RB0LD_1RC1RA_1LA0RF_1LB0LE_0LF1LD_1RA1RG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LA_1RA0LF_1RB0RE_0RF1RD_1LA1LG_0RC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1869_20 : ~halts (TM_from_str "1RB0LD_1RC1RB_1LD0RF_1RE0LA_1RB1RC_1RE1RG_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LB_1RD0LF_1LE0RA_1LB1LC_1LE1LG_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1869_21 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LA0LF_1LA0LE_1LD1LD_1RA1RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LF_1RA0RF_1RA0RE_1RD1RD_1LA1LG_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1869_22 : ~halts (TM_from_str "1RB0LE_0LB0RC_1LD0RA_1LE0RC_1LF1LG_1LA0RA_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RB0LC_1RD0LA_1RE0LC_1RF1RG_1RA0LA_0RC---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1869_23 : ~halts (TM_from_str "1RB0LE_0LB1LC_1RD1LF_1RA1LE_---0RC_0LG1LC_1RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RB1RC_1LD1RF_1LA1RE_---0LC_0RG1RC_1LD0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1869_24 : ~halts (TM_from_str "1RB0LE_0LC0RG_1RE1LD_1LC0LF_---1RA_1RA1LG_1RB0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC0LG_1LE1RD_1RC0RF_---1LA_1LA1RG_1LB0LC") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
