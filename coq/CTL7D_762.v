(* CTL7D_762.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 762) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_762_00 : ~halts (TM_from_str "1RB0RG_0RC0RC_1RD1LE_1RE1RF_1LF0RD_1RA0LF_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0LC_1LD1RE_1LE1LF_1RF0LD_1LA0RF_---1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_762_01 : ~halts (TM_from_str "1RB0RG_0RC0RD_0LD0LE_1LE0RG_1RF1LC_---1RA_1LC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0LD_0RD0RE_1RE0LG_1LF1RC_---1LA_1RC0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_762_02 : ~halts (TM_from_str "1RB0RG_0RC0RD_0LD0LE_1LE0RG_1RF1LC_---1RA_1LC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0LD_0RD0RE_1RE0LG_1LF1RC_---1LA_1RC0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_762_03 : ~halts (TM_from_str "1RB0RG_0RC0RD_0RD1LA_1LE0LE_0LD0LF_1RF0RA_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0LD_0LD1RA_1RE0RE_0RD0RF_1LF0LA_---1LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_762_04 : ~halts (TM_from_str "1RB0RG_0RC0RD_1LD0LE_1LE0LA_1RA1LF_1LE0LC_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0LD_1RD0RE_1RE0RA_1LA1RF_1RE0RC_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_762_05 : ~halts (TM_from_str "1RB0RG_0RC0RD_1LD0LE_1RE0LC_1RF1LC_0LF1RA_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0LD_1RD0RE_1LE0RC_1LF1RC_0RF1LA_0LC---") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_762_06 : ~halts (TM_from_str "1RB0RG_0RC0RD_1LD0LE_1RE1LA_0RB0LF_---1LG_1LA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0LD_1RD0RE_1LE1RA_0LB0RF_---1RG_1RA1RC") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_762_07 : ~halts (TM_from_str "1RB0RG_0RC0RD_1LD1RB_0LE1RA_1LB0LF_1LE0LB_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0LD_1RD1LB_0RE1LA_1RB0RF_1RE0RB_---1LD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_762_08 : ~halts (TM_from_str "1RB0RG_0RC0RD_1RD1RF_0RE1LF_1LC0RA_0LF0LA_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0LD_1LD1LF_0LE1RF_1RC0LA_0RF0RA_0RE---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_762_09 : ~halts (TM_from_str "1RB0RG_0RC0RE_1LD---_1LE1LG_1LF0LE_0RA0LD_1LD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0LE_1RD---_1RE1RG_1RF0RE_0LA0RD_1RD1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_762_10 : ~halts (TM_from_str "1RB0RG_0RC0RE_1LD0LA_0LE1LC_0RA1LF_1RC0LF_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0LE_1RD0RA_0RE1RC_0LA1RF_1LC0RF_0RE---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_762_11 : ~halts (TM_from_str "1RB0RG_0RC0RE_1LD0LA_0LE1LC_0RA1LF_1RC0LF_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0LE_1RD0RA_0RE1RC_0LA1RF_1LC0RF_1LB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_762_12 : ~halts (TM_from_str "1RB0RG_0RC0RE_1LD0LC_0LE1LC_1LG0RF_1LB---_1RA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0LE_1RD0RC_0RE1RC_1RG0LF_1RB---_1LA0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_762_13 : ~halts (TM_from_str "1RB0RG_0RC0RE_1LD0RD_1LE0LA_1LF0LD_1RA---_1RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0LE_1RD0LD_1RE0RA_1RF0RD_1LA---_1LA1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_762_14 : ~halts (TM_from_str "1RB0RG_0RC0RE_1LD1RF_1LB1LG_---0LC_0RD0LG_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0LE_1RD1LF_1RB1RG_---0RC_0LD0RG_1LA0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_762_15 : ~halts (TM_from_str "1RB0RG_0RC0RF_1LC1RD_1LE0LE_1RB0LF_1RA0LD_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0LF_1RC1LD_1RE0RE_1LB0RF_1LA0RD_0RF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_762_16 : ~halts (TM_from_str "1RB0RG_0RC0RF_1LC1RD_1LG0LE_1LD1RF_0RC---_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0LF_1RC1LD_1RG0RE_1RD1LF_0LC---_1LA0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_762_17 : ~halts (TM_from_str "1RB0RG_0RC0RF_1LD---_1LE0LD_1LF1LD_0RG0LE_0RB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0LF_1RD---_1RE0RD_1RF1RD_0LG0RE_0LB1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_762_18 : ~halts (TM_from_str "1RB0RG_0RC0RF_1LD0LE_0LE1LD_1LF0LC_1RA0RE_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0LF_1RD0RE_0RE1RD_1RF0RC_1LA0LE_1LB---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_762_19 : ~halts (TM_from_str "1RB0RG_0RC0RF_1LD0LF_0LE1LB_1LB0RC_1RA0LC_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0LF_1RD0RF_0RE1RB_1RB0LC_1LA0RC_1RB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_762_20 : ~halts (TM_from_str "1RB0RG_0RC0RF_1LD0RA_0LD1LE_0LA1RF_0RE0LD_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0LF_1RD0LA_0RD1RE_0RA1LF_0LE0RD_0RD---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_762_21 : ~halts (TM_from_str "1RB0RG_0RC0RF_1LD1LC_0LE0LA_1RA1LC_---1RD_0RE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0LF_1RD1RC_0RE0RA_1LA1RC_---1LD_0LE0RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_762_22 : ~halts (TM_from_str "1RB0RG_0RC0RF_1LD1RA_0LE0RG_0RB1LF_0LA0LD_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0LF_1RD1LA_0RE0LG_0LB1RF_0RA0RD_0RD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_762_23 : ~halts (TM_from_str "1RB0RG_0RC0RF_1LD1RA_0LE1RF_0RB1LF_0LA0LD_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0LF_1RD1LA_0RE1LF_0LB1RF_0RA0RD_0RD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_762_24 : ~halts (TM_from_str "1RB0RG_0RC0RF_1LD1RE_1LC0LF_0RA0LD_1LA1RB_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0LF_1RD1LE_1RC0RF_0LA0RD_1RA1LB_---0LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
