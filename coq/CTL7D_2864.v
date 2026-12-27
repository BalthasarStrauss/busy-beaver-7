(* CTL7D_2864.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2864) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2864_00 : ~halts (TM_from_str "1RB0RG_1LC0LF_0LA0LD_1RE0LE_0RB1LA_0RD---_0LE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0RF_0RA0RD_1LE0RE_0LB1RA_0LD---_0RE0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2864_01 : ~halts (TM_from_str "1RB0RG_1LC0RA_1LE1LD_1LC---_0LF0LC_1LA1RG_0RC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LA_1RE1RD_1RC---_0RF0RC_1RA1LG_0LC1LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2864_02 : ~halts (TM_from_str "1RB0RG_1LC0RD_1RF0LD_1LE1LA_0LF0LB_0RA0RC_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LD_1LF0RD_1RE1RA_0RF0RB_0LA0LC_1RA---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2864_03 : ~halts (TM_from_str "1RB0RG_1LC0RE_0LF0LD_1RA0LF_0RC1RD_1RD0LD_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LE_0RF0RD_1LA0RF_0LC1LD_1LD0RD_1RE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2864_04 : ~halts (TM_from_str "1RB0RG_1LC0RE_1RF0LD_0LE---_0LC0RA_1LA1RG_1LF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LE_1LF0RD_0RE---_0RC0LA_1RA1LG_1RF1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2864_05 : ~halts (TM_from_str "1RB0RG_1LC0RE_1RF0LD_1LE0LC_0RF1LC_1LC1RA_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LE_1LF0RD_1RE0RC_0LF1RC_1RC1LA_0RE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2864_06 : ~halts (TM_from_str "1RB0RG_1LC0RF_1LD1LC_0LE0LC_0RA1RG_---0LG_1RE0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LF_1RD1RC_0RE0RC_0LA1LG_---0RG_1LE0LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2864_07 : ~halts (TM_from_str "1RB0RG_1LC0RF_1LE1LD_0LC0LA_0LF---_1RA1RG_1RC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LF_1RE1RD_0RC0RA_0RF---_1LA1LG_1LC1LB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2864_08 : ~halts (TM_from_str "1RB0RG_1LC1LA_0LA1RD_0RB1LE_---0LF_1RA0LD_0LD1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1RA_0RA1LD_0LB1RE_---0RF_1LA0RD_0RD1LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2864_09 : ~halts (TM_from_str "1RB0RG_1LC1LF_1RE1LD_0LE1LC_0RA0LC_1RE1RF_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1RF_1LE1RD_0RE1RC_0LA0RC_1LE1LF_---0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2864_10 : ~halts (TM_from_str "1RB0RG_1LC1RB_1RA0LD_1RE0LG_1RF0RD_---1RC_1LD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LB_1LA0RD_1LE0RG_1LF0LD_---1LC_1RD1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2864_11 : ~halts (TM_from_str "1RB0RG_1LC1RC_0RA0LD_0LE0LD_1RD0LF_1RF0LB_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LC_0LA0RD_0RE0RD_1LD0RF_1LF0RB_0RD---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2864_12 : ~halts (TM_from_str "1RB0RG_1LC1RE_1LA0LD_0LB1LC_1RA1RF_0RA---_0RC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LE_1RA0RD_0RB1RC_1LA1LF_0LA---_0LC0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2864_13 : ~halts (TM_from_str "1RB0RG_1LC1RE_1RE0LD_1LB1RF_0RF0LE_0RA1RD_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LE_1LE0RD_1RB1LF_0LF0RE_0LA1LD_---1LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2864_14 : ~halts (TM_from_str "1RB0RG_1LC1RF_0LA0LD_1LE1LC_1RF0RA_0RC0RE_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LF_0RA0RD_1RE1RC_1LF0LA_0LC0LE_0RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2864_15 : ~halts (TM_from_str "1RB0RG_1RC---_1LD0RA_1RF0LE_1LC0LC_1LA1RA_0RD1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC---_1RD0LA_1LF0RE_1RC0RC_1RA1LA_0LD1RE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2864_16 : ~halts (TM_from_str "1RB0RG_1RC---_1RD0RD_1LE0LF_1RA1LD_0RC0LE_1LD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC---_1LD0LD_1RE0RF_1LA1RD_0LC0RE_1RD1LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2864_17 : ~halts (TM_from_str "1RB0RG_1RC0LA_1LD0LD_1RE0LC_1RD0RF_1RA1RB_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RA_1RD0RD_1LE0RC_1LD0LF_1LA1LB_0LF---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2864_18 : ~halts (TM_from_str "1RB0RG_1RC0LD_1RD0RA_0LE0LF_0LB1LE_1LB1LC_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RD_1LD0LA_0RE0RF_0RB1RE_1RB1RC_1LC---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2864_19 : ~halts (TM_from_str "1RB0RG_1RC0LE_0RD1RA_1LA0RF_0LB1LE_---1RG_0RB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RE_0LD1LA_1RA0LF_0RB1RE_---1LG_0LB0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2864_20 : ~halts (TM_from_str "1RB0RG_1RC0LE_0RD1RF_1LE1RA_1LB0LB_0RE1LE_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RE_0LD1LF_1RE1LA_1RB0RB_0LE1RE_---0RB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2864_21 : ~halts (TM_from_str "1RB0RG_1RC0LE_1RD0RE_1LB1RF_1RA1LF_0LF0LD_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RE_1LD0LE_1RB1LF_1LA1RF_0RF0RD_0LE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2864_22 : ~halts (TM_from_str "1RB0RG_1RC0LE_1RD1RA_1LB0LA_1RF0LF_1RD1LE_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RE_1LD1LA_1RB0RA_1LF0RF_1LD1RE_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2864_23 : ~halts (TM_from_str "1RB0RG_1RC0LF_1RD---_0LE0RA_1RD1LF_1RG0LE_0LB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RF_1LD---_0RE0LA_1LD1RF_1LG0RE_0RB1RG") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2864_24 : ~halts (TM_from_str "1RB0RG_1RC0RA_1RD0LF_0RE0LB_1RF1RA_1LC0LC_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LA_1LD0RF_0LE0RB_1LF1LA_1RC0RC_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
