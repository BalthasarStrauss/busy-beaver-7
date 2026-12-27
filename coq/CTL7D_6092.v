(* CTL7D_6092.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6092) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6092_00 : ~halts (TM_from_str "1RB0RC_1RC0RA_1LD1RC_0RA1LE_0LG1LF_0LE0LD_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC0LA_1RD1LC_0LA1RE_0RG1RF_0RE0RD_0RC---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6092_01 : ~halts (TM_from_str "1RB0RC_1RC0RA_1RD0RC_1LE1RC_1LF1LD_0LG0LB_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC0LA_1LD0LC_1RE1LC_1RF1RD_0RG0RB_0RD---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6092_02 : ~halts (TM_from_str "1RB0RD_0RC---_1LD0LG_0RE1LC_1LD1RF_0LD1RE_0LA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC---_1RD0RG_0LE1RC_1RD1LF_0RD1LE_0RA1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6092_03 : ~halts (TM_from_str "1RB0RD_1LB0LC_0RD1LE_0LE0RB_0RF0LG_1RA1LD_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RB0RC_0LD1RE_0RE0LB_0LF0RG_1LA1RD_1RF---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6092_04 : ~halts (TM_from_str "1RB0RD_1LC---_0LC1RA_0RB0RE_0RF0RA_1LG1LC_1LF1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC---_0RC1LA_0LB0LE_0LF0LA_1RG1RC_1RF1LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6092_05 : ~halts (TM_from_str "1RB0RD_1LC---_0LC1RA_0RE1LD_0RF0RF_0RB0RG_1LG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC---_0RC1LA_0LE1RD_0LF0LF_0LB0LG_1RG0LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6092_06 : ~halts (TM_from_str "1RB0RD_1LC---_1LG1LD_1RE0LC_---0RF_1RA1RF_0RA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC---_1RG1RD_1LE0RC_---0LF_1LA1LF_0LA1RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6092_07 : ~halts (TM_from_str "1RB0RD_1LC0LG_0LC1RA_0RE0RA_0RB0RF_0RB---_1LG1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0RG_0RC1LA_0LE0LA_0LB0LF_0LB---_1RG1RA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6092_08 : ~halts (TM_from_str "1RB0RD_1LC0RD_0LC1RA_0RB0RE_1LF---_0LG0RB_1LF1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LD_0RC1LA_0LB0LE_1RF---_0RG0LB_1RF1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6092_09 : ~halts (TM_from_str "1RB0RD_1LC0RF_0LC1RA_0RE---_0RB1LF_1LF0RG_0RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LF_0RC1LA_0LE---_0LB1RF_1RF0LG_0LD0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6092_10 : ~halts (TM_from_str "1RB0RD_1LC1RA_1RE1LD_0RA1LE_0LF1LC_0LG1LF_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LA_1LE1RD_0LA1RE_0RF1RC_0RG1RF_1RD---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6092_11 : ~halts (TM_from_str "1RB0RD_1RC1RD_1LA1RC_1RA1LE_0LF1LB_1LG0LC_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1LD_1RA1LC_1LA1RE_0RF1RB_1RG0RC_---0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6092_12 : ~halts (TM_from_str "1RB0RE_0RC0RA_0LD1LG_0LE---_1LF1RE_0RA1LC_0LC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0LA_0RD1RG_0RE---_1RF1LE_0LA1RC_0RC0RF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6092_13 : ~halts (TM_from_str "1RB0RE_0RC0RB_1RD1RA_0LE1LD_1LB1LF_1LG---_0LG1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0LB_1LD1LA_0RE1RD_1RB1RF_1RG---_0RG1RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6092_14 : ~halts (TM_from_str "1RB0RE_1LC0LB_1LF1LD_0RA0RA_0RB1RE_1LG1LB_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RB_1RF1RD_0LA0LA_0LB1LE_1RG1RB_1LC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6092_15 : ~halts (TM_from_str "1RB0RE_1LC0LB_1LF1LD_1RC0RA_0RB1RE_1LG1LB_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RB_1RF1RD_1LC0LA_0LB1LE_1RG1RB_0LC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6092_16 : ~halts (TM_from_str "1RB0RE_1LC0LF_---0LD_1RE1LG_1LF1RA_1LB1RE_0RG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RF_---0RD_1LE1RG_1RF1LA_1RB1LE_0LG0RA") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6092_17 : ~halts (TM_from_str "1RB0RE_1LC1RA_0LG0LD_1RE1LF_1LA0RE_1LE0LC_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LA_0RG0RD_1LE1RF_1RA0LE_1RE0RC_0RF---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6092_18 : ~halts (TM_from_str "1RB0RE_1LC1RA_1LD0LC_0RA0LE_1LF0LG_0RB---_1RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LA_1RD0RC_0LA0RE_1RF0RG_0LB---_1LD0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6092_19 : ~halts (TM_from_str "1RB0RE_1LC1RE_0LE1LD_0LB0RF_1RA0LF_1LD0LG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LE_0RE1RD_0RB0LF_1LA0RF_1RD0RG_0RD---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6092_20 : ~halts (TM_from_str "1RB0RE_1LC1RF_1LD1LB_1LE1RC_1RA1LF_0RA0LG_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LF_1RD1RB_1RE1LC_1LA1RF_0LA0RG_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6092_21 : ~halts (TM_from_str "1RB0RE_1RC0RC_1LD0RG_0LD1RA_0LF---_1LF0RB_1LF0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0LC_1RD0LG_0RD1LA_0RF---_1RF0LB_1RF0LF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6092_22 : ~halts (TM_from_str "1RB0RE_1RC1LE_1LD0RC_1LG0LE_1LB1RF_0RB---_0LD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1RE_1RD0LC_1RG0RE_1RB1LF_0LB---_0RD0RA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6092_23 : ~halts (TM_from_str "1RB0RF_0LB1LC_0LD0LE_0RA1LF_0RD---_0LG1LE_1RD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RB1RC_0RD0RE_0LA1RF_0LD---_0RG1RE_1LD0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6092_24 : ~halts (TM_from_str "1RB0RF_0LB1LC_1RD0LG_1LF0RE_0RF1RE_1LD0LA_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RB1RC_1LD0RG_1RF0LE_0LF1LE_1RD0RA_---1RC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
