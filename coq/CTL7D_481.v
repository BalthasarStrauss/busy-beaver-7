(* CTL7D_481.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 481) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_481_00 : ~halts (TM_from_str "1RB0LC_1LA0RE_1RD0LA_1RB1RG_1RF1LD_0RC1RD_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LE_1LD0RA_1LB1LG_1LF1RD_0LC1LD_0LD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_481_01 : ~halts (TM_from_str "1RB0LC_1LA1LD_0LB0LG_1LE1RE_1LB0RF_1RD0RD_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1RD_0RB0RG_1RE1LE_1RB0LF_1LD0LD_0RC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_481_02 : ~halts (TM_from_str "1RB0LC_1LA1LD_1LA0LA_0RF0RE_1RD1RE_1LB1RG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1RD_1RA0RA_0LF0LE_1LD1LE_1RB1LG_0LC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_481_03 : ~halts (TM_from_str "1RB0LC_1LA1RE_0RD0LA_0LB0RG_0RF---_1LF0RC_0LC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LE_0LD0RA_0RB0LG_0LF---_1RF0LC_0RC1LA") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_481_04 : ~halts (TM_from_str "1RB0LC_1LC---_1LE1LD_0LE1LC_0RF1LA_1RG1RF_0LE1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC---_1RE1RD_0RE1RC_0LF1RA_1LG1LF_0RE1LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_481_05 : ~halts (TM_from_str "1RB0LC_1LC0LD_1LA0LB_0RB1RE_1RF---_0RA1RG_0LB1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0RD_1RA0RB_0LB1LE_1LF---_0LA1LG_0RB1LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_481_06 : ~halts (TM_from_str "1RB0LC_1LC0RD_0LD1LA_1RE0LE_1RF1LG_1RA1LB_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LD_0RD1RA_1LE0RE_1LF1RG_1LA1RB_---0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_481_07 : ~halts (TM_from_str "1RB0LC_1LC0RF_1LA0LD_0LE---_1LC0RB_1RB1RG_0RE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LF_1RA0RD_0RE---_1RC0LB_1LB1LG_0LE0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_481_08 : ~halts (TM_from_str "1RB0LC_1LC0RF_1LE0RD_1LG0RB_1LA0LD_0LB0RA_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LF_1RE0LD_1RG0LB_1RA0RD_0RB0LA_1LE---") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_481_09 : ~halts (TM_from_str "1RB0LC_1LC0RF_1LE1RD_1LG0LA_1LA1LE_1RA1LA_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LF_1RE1LD_1RG0RA_1RA1RE_1LA1RA_---1RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_481_10 : ~halts (TM_from_str "1RB0LC_1LC1LB_1RD1LA_0RG1RE_---0RF_0LC0RB_0LF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1RB_1LD1RA_0LG1LE_---0LF_0RC0LB_0RF1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_481_11 : ~halts (TM_from_str "1RB0LC_1LC1RB_0LA0LD_1RE0LD_0RF1RG_0RB1RD_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LB_0RA0RD_1LE0RD_0LF1LG_0LB1LD_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_481_12 : ~halts (TM_from_str "1RB0LC_1LC1RB_1LF1LD_1LA0LE_---1RD_1RG0LF_1RG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LB_1RF1RD_1RA0RE_---1LD_1LG0RF_1LG0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_481_13 : ~halts (TM_from_str "1RB0LC_1LC1RD_0LA1LD_1RE1LC_1LB1RF_0RG0RB_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LD_0RA1RD_1LE1RC_1RB1LF_0LG0LB_0LE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_481_14 : ~halts (TM_from_str "1RB0LC_1LC1RE_0LA0LD_1RE1RG_0RF0RA_1LC1RD_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LE_0RA0RD_1LE1LG_0LF0LA_1RC1LD_0LB---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_481_15 : ~halts (TM_from_str "1RB0LC_1LC1RF_1RG1LD_0LE1RA_1LA1LE_0RB1RB_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LF_1LG1RD_0RE1LA_1RA1RE_0LB1LB_---1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_481_16 : ~halts (TM_from_str "1RB0LC_1LC1RG_---0LD_1LE1LA_0LF0LE_1RF0RA_1LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LG_---0RD_1RE1RA_0RF0RE_1LF0LA_1RG1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_481_17 : ~halts (TM_from_str "1RB0LC_1RC---_1LD0LC_0RE1RD_1LF1RF_1RG0RD_1RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC---_1RD0RC_0LE1LD_1RF1LF_1LG0LD_1LA1RG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_481_18 : ~halts (TM_from_str "1RB0LC_1RC0LB_1LD0RA_1RE1LC_1LB1RF_1RE0RG_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0RB_1RD0LA_1LE1RC_1RB1LF_1LE0LG_---1LC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_481_19 : ~halts (TM_from_str "1RB0LC_1RC0RA_1LD1RE_0LG1LC_1LB0RF_---0RB_0LA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LA_1RD1LE_0RG1RC_1RB0LF_---0LB_0RA1RA") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_481_20 : ~halts (TM_from_str "1RB0LC_1RC0RA_1LD1RF_0LE0LD_1LA0RC_1RA1RG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LA_1RD1LF_0RE0RD_1RA0LC_1LA1LG_0LE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_481_21 : ~halts (TM_from_str "1RB0LC_1RC0RB_1LD0RA_0LF0LE_1LA1LC_1LG1LC_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LB_1RD0LA_0RF0RE_1RA1RC_1RG1RC_0LC---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_481_22 : ~halts (TM_from_str "1RB0LC_1RC0RB_1LD0RA_1LA1LE_1LF0RA_0LE1LG_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LB_1RD0LA_1RA1RE_1RF0LA_0RE1RG_1RD---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_481_23 : ~halts (TM_from_str "1RB0LC_1RC0RE_1LD0LF_1LA1LB_1RB1RF_1RG1LA_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LE_1RD0RF_1RA1RB_1LB1LF_1LG1RA_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_481_24 : ~halts (TM_from_str "1RB0LC_1RC0RF_1LD0RE_0LG1LC_---0LF_0LD1RG_1RG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LF_1RD0LE_0RG1RC_---0RF_0RD1LG_1LG0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
