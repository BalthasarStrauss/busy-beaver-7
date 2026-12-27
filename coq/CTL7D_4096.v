(* CTL7D_4096.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4096) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4096_00 : ~halts (TM_from_str "1RB1LB_1LC1RC_0RF1LD_1LA0RE_0RG0LC_1LE1RE_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC1LC_0LF1RD_1RA0LE_0LG0RC_1RE1LE_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4096_01 : ~halts (TM_from_str "1RB1LB_1LC1RE_0LD1LD_0RA0LC_---0RF_0RA1RG_1RA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC1LE_0RD1RD_0LA0RC_---0LF_0LA1LG_1LA1LA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4096_02 : ~halts (TM_from_str "1RB1LB_1RC---_1LD0RE_1LE1LD_0RA0RF_0LF1LG_0LD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC---_1RD0LE_1RE1RD_0LA0LF_0RF1RG_0RD0RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4096_03 : ~halts (TM_from_str "1RB1LB_1RC0LA_1LD1RG_0RG0LE_0LD0LF_0LD1LE_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0RA_1RD1LG_0LG0RE_0RD0RF_0RD1RE_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4096_04 : ~halts (TM_from_str "1RB1LB_1RC0LA_1RD0LB_0RE1RG_1RF0LB_1LA1RD_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0RA_1LD0RB_0LE1LG_1LF0RB_1RA1LD_1LE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4096_05 : ~halts (TM_from_str "1RB1LB_1RC0LG_1RD0RB_1RE1RA_0RF---_1LG0LB_1LB1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0RG_1LD0LB_1LE1LA_0LF---_1RG0RB_1RB1RF") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4096_06 : ~halts (TM_from_str "1RB1LB_1RC0RF_1LD0RB_1LE0LC_0RA0LD_1RE0RG_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0LF_1RD0LB_1RE0RC_0LA0RD_1LE0LG_1LB---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4096_07 : ~halts (TM_from_str "1RB1LB_1RC0RF_1RD0LC_1LE1RA_1RC1LC_---1RG_1LE0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0LF_1LD0RC_1RE1LA_1LC1RC_---1LG_1RE0LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4096_08 : ~halts (TM_from_str "1RB1LB_1RC1RE_0RD0RG_1LD1RA_0LD0LF_0RC0LA_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC1LE_0LD0LG_1RD1LA_0RD0RF_0LC0RA_1LF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4096_09 : ~halts (TM_from_str "1RB1LC_0LA0LE_1RD1RF_1LB0RC_1LF---_1LG0LD_1LB1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA0RE_1LD1LF_1RB0LC_1RF---_1RG0RD_1RB1RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4096_10 : ~halts (TM_from_str "1RB1LC_0LA0RF_1RD0LC_1RB1RE_1LC---_1RG0LE_0LG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA0LF_1LD0RC_1LB1LE_1RC---_1LG0RE_0RG0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4096_11 : ~halts (TM_from_str "1RB1LC_0LA1LD_1LA0LA_0RF1RE_1RG0RB_---1RG_1LA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1RD_1RA0RA_0LF1LE_1LG0LB_---1LG_1RA1LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4096_12 : ~halts (TM_from_str "1RB1LC_0LA1LD_1LA0LA_1LD0RE_---1RF_0RG1RD_0LC1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1RD_1RA0RA_1RD0LE_---1LF_0LG1LD_0RC1LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4096_13 : ~halts (TM_from_str "1RB1LC_0LA1LD_1LA0RG_1LB1RE_1RF0RD_0RD0RC_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1RD_1RA0LG_1RB1LE_1LF0LD_0LD0LC_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4096_14 : ~halts (TM_from_str "1RB1LC_0LA1LD_1LA0RG_1LB1RE_1RF0RD_1RA0RC_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1RD_1RA0LG_1RB1LE_1LF0LD_1LA0LC_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4096_15 : ~halts (TM_from_str "1RB1LC_0LA1LF_1RD0LD_0RG1LE_---0RB_0LC1LF_1LA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1RF_1LD0RD_0LG1RE_---0LB_0RC1RF_1RA1LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4096_16 : ~halts (TM_from_str "1RB1LC_0LA1RC_1LD0LC_0LE0LG_1RF---_0RG1RA_0RB1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1LC_1RD0RC_0RE0RG_1LF---_0LG1LA_0LB1LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4096_17 : ~halts (TM_from_str "1RB1LC_0LA1RD_1LA0LA_0RE1LD_---1RF_1LA1RG_0RB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1LD_1RA0RA_0LE1RD_---1LF_1RA1LG_0LB1LG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4096_18 : ~halts (TM_from_str "1RB1LC_0LA1RD_1LA0LA_0RF1RE_1RB1LB_---1RG_0RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1LD_1RA0RA_0LF1LE_1LB1RB_---1LG_0LA1LB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4096_19 : ~halts (TM_from_str "1RB1LC_0LA1RD_1LA0LA_0RF1RE_1RB1RE_---1RG_0RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1LD_1RA0RA_0LF1LE_1LB1LE_---1LG_0LA1LB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4096_20 : ~halts (TM_from_str "1RB1LC_0LA1RD_1LA0LF_0RG1RE_0RB1LB_1LC1LC_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1LD_1RA0RF_0LG1LE_0LB1RB_1RC1RC_---1LC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4096_21 : ~halts (TM_from_str "1RB1LC_0LA1RE_0RD0LA_1LA1LD_0RG1RF_0RB1RF_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1LE_0LD0RA_1RA1RD_0LG1LF_0LB1LF_---1LD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4096_22 : ~halts (TM_from_str "1RB1LC_0LC0LE_1LG0LD_1LA0RE_0RF0LE_1RD---_0LE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RC0RE_1RG0RD_1RA0LE_0LF0RE_1LD---_0RE0RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4096_23 : ~halts (TM_from_str "1RB1LC_0LC0RF_1LG1LD_0LE0LA_1LA0LE_1LA1RF_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RC0LF_1RG1RD_0RE0RA_1RA0RE_1RA1LF_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4096_24 : ~halts (TM_from_str "1RB1LC_0LC1RF_1RD1LD_0LE0LC_0RF1LA_1RG1RF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RC1LF_1LD1RD_0RE0RC_0LF1RA_1LG1LF_---0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
