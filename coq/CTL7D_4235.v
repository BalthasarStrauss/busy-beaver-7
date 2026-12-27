(* CTL7D_4235.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4235) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4235_00 : ~halts (TM_from_str "1RB0LA_1LC0RD_0LC1LA_0RB1RE_1RB0LF_1RE1LG_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LD_0RC1RA_0LB1LE_1LB0RF_1LE1RG_1RE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4235_01 : ~halts (TM_from_str "1RB0LA_1LC0RE_0LE0LD_0LC1LG_0RF1RA_1LA1RF_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LE_0RE0RD_0RC1RG_0LF1LA_1RA1LF_1LB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4235_02 : ~halts (TM_from_str "1RB0LA_1LC0RF_1LG1LD_1LE1LC_1RB1RA_0RC0RE_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LF_1RG1RD_1RE1RC_1LB1LA_0LC0LE_0RF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4235_03 : ~halts (TM_from_str "1RB0LA_1LC1LF_---1LD_0LE0LA_0RF0LB_1RB1RG_1RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1RF_---1RD_0RE0RA_0LF0RB_1LB1LG_1LA0LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4235_04 : ~halts (TM_from_str "1RB0LA_1LC1RE_1LF0LD_1RE0LE_0RB1LG_1RE0RD_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1LE_1RF0RD_1LE0RE_0LB1RG_1LE0LD_---0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4235_05 : ~halts (TM_from_str "1RB0LA_1RC---_0RD1RC_1RE0LG_1RF0RF_1LG1RA_0LD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC---_0LD1LC_1LE0RG_1LF0LF_1RG1LA_0RD1RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4235_06 : ~halts (TM_from_str "1RB0LA_1RC0LE_1RD0RF_1LB1LD_---0LD_0RA1LG_0LF1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0RE_1LD0LF_1RB1RD_---0RD_0LA1RG_0RF1RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4235_07 : ~halts (TM_from_str "1RB0LA_1RC0RD_1LB0RD_1RF0LE_1LA1RG_1RE1RC_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LD_1RB0LD_1LF0RE_1RA1LG_1LE1LC_0LF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4235_08 : ~halts (TM_from_str "1RB0LA_1RC1LB_0LD0RB_1LG1RE_1RF1LA_1RD---_1LB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1RB_0RD0LB_1RG1LE_1LF1RA_1LD---_1RB0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4235_09 : ~halts (TM_from_str "1RB0LA_1RC1LG_1RD0LF_1LE0RG_1LA1LF_0LE1LE_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1RG_1LD0RF_1RE0LG_1RA1RF_0RE1RE_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4235_10 : ~halts (TM_from_str "1RB0LB_0LC1LE_0RF0LD_1LA1RC_0LG1LC_1LC1RF_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC1RE_0LF0RD_1RA1LC_0RG1RC_1RC1LF_---0LD") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4235_11 : ~halts (TM_from_str "1RB0LB_0RC---_1RD0LA_1LE0RF_0LA0LD_0LG1RF_1RD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC---_1LD0RA_1RE0LF_0RA0RD_0RG1LF_1LD0LB") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4235_12 : ~halts (TM_from_str "1RB0LB_0RC0LG_1LD1RB_1LE0LA_1LA0LF_0RE1LC_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC0RG_1RD1LB_1RE0RA_1RA0RF_0LE1RC_---1LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4235_13 : ~halts (TM_from_str "1RB0LB_0RC0RB_0LD0LF_1RE0LA_1LD0LG_1LF1LE_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC0LB_0RD0RF_1LE0RA_1RD0RG_1RF1RE_---0LA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4235_14 : ~halts (TM_from_str "1RB0LB_0RC0RD_1RD0LF_0RE1LC_1LF1RB_0LG---_1LB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC0LD_1LD0RF_0LE1RC_1RF1LB_0RG---_1RB0RA") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4235_15 : ~halts (TM_from_str "1RB0LB_0RC1LA_1RD0RE_1LE0LF_1RB0LD_0LD1LG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1RA_1LD0LE_1RE0RF_1LB0RD_0RD1RG_0RE---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4235_16 : ~halts (TM_from_str "1RB0LB_0RC1RB_1LD0RD_0LE1RG_1RF0LF_1RA0LE_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1LB_1RD0LD_0RE1LG_1LF0RF_1LA0RE_1RE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4235_17 : ~halts (TM_from_str "1RB0LB_1LA0LC_1LB1RD_0RE0LA_0RF1RB_0RG0LF_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RA0RC_1RB1LD_0LE0RA_0LF1LB_0LG0RF_1LC---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4235_18 : ~halts (TM_from_str "1RB0LB_1LA0LC_1LC1LD_1RE0LB_0RF0RD_0LA1RG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RA0RC_1RC1RD_1LE0RB_0LF0LD_0RA1LG_0LE---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4235_19 : ~halts (TM_from_str "1RB0LB_1LB1LC_0LD0LA_1RE1LG_0RF0RG_---1RE_0RB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RB1RC_0RD0RA_1LE1RG_0LF0LG_---1LE_0LB1LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4235_20 : ~halts (TM_from_str "1RB0LB_1LC0LA_1RD1RC_1LA0RE_1RF1RG_0LE0LC_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0RA_1LD1LC_1RA0LE_1LF1LG_0RE0RC_1LC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4235_21 : ~halts (TM_from_str "1RB0LB_1LC0RE_1RD0LD_1RA0LC_1RF---_1RD1RG_0RD0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LE_1LD0RD_1LA0RC_1LF---_1LD1LG_0LD0LG") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4235_22 : ~halts (TM_from_str "1RB0LB_1LC1RD_1LD1LC_0RE1LF_---1RA_0LC1LG_0LF1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LD_1RD1RC_0LE1RF_---1LA_0RC1RG_0RF1RB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4235_23 : ~halts (TM_from_str "1RB0LB_1LC1RF_1RE0LD_1LC0LD_1RA1LE_0RE1RG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LF_1LE0RD_1RC0RD_1LA1RE_0LE1LG_0LD---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4235_24 : ~halts (TM_from_str "1RB0LB_1RC0LA_1RD0LD_1LA0RE_1RF---_1RB1RG_0RB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RA_1LD0RD_1RA0LE_1LF---_1LB1LG_0LB0LG") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
