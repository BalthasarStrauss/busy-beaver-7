(* CTL7D_3445.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3445) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3445_00 : ~halts (TM_from_str "1RB0RG_0RC1RE_1LD1RA_1LB1LG_---0LF_1LD1LF_1RF0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1LE_1RD1LA_1RB1RG_---0RF_1RD1RF_1LF0LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3445_01 : ~halts (TM_from_str "1RB0RG_1LB0LC_1RD0RF_1LE1RA_1LF0LF_1RC0LE_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RB0RC_1LD0LF_1RE1LA_1RF0RF_1LC0RE_0RC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3445_02 : ~halts (TM_from_str "1RB0RG_1LB0RC_0RE0LD_1LC0LG_1RF1RA_1LD0RB_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RB0LC_0LE0RD_1RC0RG_1LF1LA_1RD0LB_0RA---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3445_03 : ~halts (TM_from_str "1RB0RG_1LC0RA_1RB1LD_1RE0LC_0LD0RF_1RC0LD_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LA_1LB1RD_1LE0RC_0RD0LF_1LC0RD_---1RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3445_04 : ~halts (TM_from_str "1RB0RG_1LC0RB_1RE0LD_0LC0LF_1RA0LF_1LD0RE_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LB_1LE0RD_0RC0RF_1LA0RF_1RD0LE_1LC---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3445_05 : ~halts (TM_from_str "1RB0RG_1LC0RD_---1LA_0LA1RE_0RF1LC_1LD1RE_0LE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LD_---1RA_0RA1LE_0LF1RC_1RD1LE_0RE0RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3445_06 : ~halts (TM_from_str "1RB0RG_1LC0RE_1RD0LD_1RA0LC_1RF0LE_1RA1RB_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LE_1LD0RD_1LA0RC_1LF0RE_1LA1LB_0LE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3445_07 : ~halts (TM_from_str "1RB0RG_1LC0RF_---1LD_0LE0RC_1LA1LD_1RA1LF_0RC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LF_---1RD_0RE0LC_1RA1RD_1LA1RF_0LC0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3445_08 : ~halts (TM_from_str "1RB0RG_1LC1LA_0LA1RD_0RB1LE_---0LF_1RD0LD_1LC1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1RA_0RA1LD_0LB1RE_---0RF_1LD0RD_1RC1LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3445_09 : ~halts (TM_from_str "1RB0RG_1LC1LC_1RE1LD_1LC0LB_---1RF_0RA1RE_1LC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1RC_1LE1RD_1RC0RB_---1LF_0LA1LE_1RC0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3445_10 : ~halts (TM_from_str "1RB0RG_1LC1LF_1RD0LB_1RE1RD_1LB0RA_1RE1LB_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1RF_1LD0RB_1LE1LD_1RB0LA_1LE1RB_---0RC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3445_11 : ~halts (TM_from_str "1RB0RG_1LC1RA_1LD1LC_0LE0RE_0RF0LC_1RB---_0RF0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LA_1RD1RC_0RE0LE_0LF0RC_1LB---_0LF0RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3445_12 : ~halts (TM_from_str "1RB0RG_1LC1RA_1LF1RD_---0RE_1RC1RB_0RB0LF_0LC1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LA_1RF1LD_---0LE_1LC1LB_0LB0RF_0RC1RF") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3445_13 : ~halts (TM_from_str "1RB0RG_1LC1RA_1RD0LC_1LE0LA_1RF0LD_0LF0RA_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LA_1LD0RC_1RE0RA_1LF0RD_0RF0LA_1RF---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3445_14 : ~halts (TM_from_str "1RB0RG_1LC1RA_1RD0LC_1LE0RF_0LF0LE_1LC1RA_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LA_1LD0RC_1RE0LF_0RF0RE_1RC1LA_1LB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3445_15 : ~halts (TM_from_str "1RB0RG_1LC1RC_1RA0LD_1LE0LF_1RD1RF_0LA1LC_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LC_1LA0RD_1RE0RF_1LD1LF_0RA1RC_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3445_16 : ~halts (TM_from_str "1RB0RG_1LC1RE_1RB0LD_1LA0LC_0RF---_1RD1RF_0RD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LE_1LB0RD_1RA0RC_0LF---_1LD1LF_0LD1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3445_17 : ~halts (TM_from_str "1RB0RG_1LC1RF_1RF0LD_1LE0LC_0LB0LB_1RA0RC_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LF_1LF0RD_1RE0RC_0RB0RB_1LA0LC_0LD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3445_18 : ~halts (TM_from_str "1RB0RG_1LC1RG_---0LD_1RE0LE_1RF1LC_1LB0LA_1RE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LG_---0RD_1LE0RE_1LF1RC_1RB0RA_1LE1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3445_19 : ~halts (TM_from_str "1RB0RG_1LC1RG_---0LD_1RE1LF_0RD1LG_1LD0LB_1LB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LG_---0RD_1LE1RF_0LD1RG_1RD0RB_1RB1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3445_20 : ~halts (TM_from_str "1RB0RG_1RC---_1LD1LC_0LE0LD_0LF1LG_1RF1LG_0RC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC---_1RD1RC_0RE0RD_0RF1RG_1LF1RG_0LC1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3445_21 : ~halts (TM_from_str "1RB0RG_1RC---_1LD1LC_0LE0LD_0LF1RE_1RF1LG_0RC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC---_1RD1RC_0RE0RD_0RF1LE_1LF1RG_0LC1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3445_22 : ~halts (TM_from_str "1RB0RG_1RC---_1LD1RG_1LF1LE_1LF1RE_1LG1LC_1RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC---_1RD1LG_1RF1RE_1RF1LE_1RG1RC_1LA0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3445_23 : ~halts (TM_from_str "1RB0RG_1RC0LB_0RD---_1RE0RA_1LF0RA_0LB1LG_0LF0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RB_0LD---_1LE0LA_1RF0LA_0RB1RG_0RF0RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3445_24 : ~halts (TM_from_str "1RB0RG_1RC0LB_1LD0RF_1RC1LE_0RF0LF_1RD1RA_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RB_1RD0LF_1LC1RE_0LF0RF_1LD1LA_0LC---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
