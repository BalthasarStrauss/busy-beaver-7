(* CTL7D_1891.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1891) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1891_00 : ~halts (TM_from_str "1RB1LE_1LC0RD_1LA0LC_1LA1RD_1LF1LG_1RE1RE_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LD_1RA0RC_1RA1LD_1RF1RG_1LE1LE_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1891_01 : ~halts (TM_from_str "1RB1LE_1LC0RG_0LF0RD_1LA0LE_1LF1LG_1LD---_0RC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LG_0RF0LD_1RA0RE_1RF1RG_1RD---_0LC1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1891_02 : ~halts (TM_from_str "1RB1LE_1LC0RG_1LE0LD_1RE0LA_1RF0LC_1RA0RE_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LG_1RE0RD_1LE0RA_1LF0RC_1LA0LE_1LE---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1891_03 : ~halts (TM_from_str "1RB1LE_1LC1RA_1RD0LC_0LE0RB_---1RF_1LG0RA_0LB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LA_1LD0RC_0RE0LB_---1LF_1RG0LA_0RB0RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1891_04 : ~halts (TM_from_str "1RB1LE_1LC1RD_---1LA_0RG1RB_1RC0LF_0LD1LF_1RA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LD_---1RA_0LG1LB_1LC0RF_0RD1RF_1LA0LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1891_05 : ~halts (TM_from_str "1RB1LE_1RC0RA_1LD0RB_---1LC_0LF0LG_1LG1LF_0LA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LA_1RD0LB_---1RC_0RF0RG_1RG1RF_0RA0LB") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1891_06 : ~halts (TM_from_str "1RB1LE_1RC0RA_1RD0RE_1LA---_0RG0LF_1LE1LG_1LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LA_1LD0LE_1RA---_0LG0RF_1RE1RG_1RA0RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1891_07 : ~halts (TM_from_str "1RB1LE_1RC0RC_1LD1RC_0RG1LA_1RF0LD_0LG0LF_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LC_1RD1LC_0LG1RA_1LF0RD_0RG0RF_0RB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1891_08 : ~halts (TM_from_str "1RB1LE_1RC0RF_0LD1LC_0LA1LA_0RD1LF_1RG1LD_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LF_0RD1RC_0RA1RA_0LD1RF_1LG1RD_---0LD") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1891_09 : ~halts (TM_from_str "1RB1LE_1RC0RG_1RD0RB_1LE1RF_0LA1LD_---1LA_1LB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LG_1LD0LB_1RE1LF_0RA1RD_---1RA_1RB0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1891_10 : ~halts (TM_from_str "1RB1LE_1RC1LB_1LD0RB_1RD1LE_1LA0LF_1LB0LG_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1RB_1RD0LB_1LD1RE_1RA0RF_1RB0RG_---1RD") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1891_11 : ~halts (TM_from_str "1RB1LE_1RC1RB_0LD1RF_---1LA_1LA1LC_0RB1LG_1LE0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LB_0RD1LF_---1RA_1RA1RC_0LB1RG_1RE0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1891_12 : ~halts (TM_from_str "1RB1LE_1RC1RF_1LD1RD_0LG0LA_1LA1LC_1RC0LC_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LF_1RD1LD_0RG0RA_1RA1RC_1LC0RC_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1891_13 : ~halts (TM_from_str "1RB1LE_1RC1RG_1LD0LE_1RF1RA_0LC0LC_0RC0RD_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LG_1RD0RE_1LF1LA_0RC0RC_0LC0LD_0RA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1891_14 : ~halts (TM_from_str "1RB1LE_1RC1RG_1LD0LE_1RF1RA_0LC0LC_0RC0RD_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LG_1RD0RE_1LF1LA_0RC0RC_0LC0LD_1LD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1891_15 : ~halts (TM_from_str "1RB1LE_1RC1RG_1LD0LE_1RF1RA_0LC0LC_0RC0RD_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LG_1RD0RE_1LF1LA_0RC0RC_0LC0LD_1LF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1891_16 : ~halts (TM_from_str "1RB1LF_0LB0RC_1LD0RE_0LE---_0RF1RG_1LA1LC_1LF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RB0LC_1RD0LE_0RE---_0LF1LG_1RA1RC_1RF0RA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1891_17 : ~halts (TM_from_str "1RB1LF_0LC---_1LE1RD_0RC0RE_1LF0RG_0LA0LB_0LC0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC---_1RE1LD_0LC0LE_1RF0LG_0RA0RB_0RC0LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1891_18 : ~halts (TM_from_str "1RB1LF_0LC1LB_1RE0LD_0RE1LG_1LA1RD_1RD0LD_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC1RB_1LE0RD_0LE1RG_1RA1LD_1LD0RD_---0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1891_19 : ~halts (TM_from_str "1RB1LF_0RC0LB_1LD1RE_1LB0LA_0RG1RC_1LD1LF_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0RB_1RD1LE_1RB0RA_0LG1LC_1RD1RF_---0LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1891_20 : ~halts (TM_from_str "1RB1LF_0RC0RG_1LD0LA_1LE0LA_0RG1RA_1LA1LC_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0LG_1RD0RA_1RE0RA_0LG1LA_1RA1RC_---1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1891_21 : ~halts (TM_from_str "1RB1LF_0RC1LF_1RD0LD_0RE1LG_1LA0LB_0LC1LF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1RF_1LD0RD_0LE1RG_1RA0RB_0RC1RF_---0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1891_22 : ~halts (TM_from_str "1RB1LF_1LC0LA_0LA1LD_1RE1LD_1LA0RD_1LG0LB_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0RA_0RA1RD_1LE1RD_1RA0LD_1RG0RB_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1891_23 : ~halts (TM_from_str "1RB1LF_1LC0LB_1LE0LD_1RC0RA_0RD0LB_1RF1RG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0RB_1RE0RD_1LC0LA_0LD0RB_1LF1LG_0LE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1891_24 : ~halts (TM_from_str "1RB1LF_1LC0LE_1RA1LD_1LE1LC_1RC0RG_---0LG_1RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0RE_1LA1RD_1RE1RC_1LC0LG_---0RG_1LA0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
