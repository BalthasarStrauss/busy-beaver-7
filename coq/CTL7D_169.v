(* CTL7D_169.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 169) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_169_00 : ~halts (TM_from_str "1RB1RF_1LC0RA_1LD0LC_0LE0RC_1LF0LF_0RB0LG_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LA_1RD0RC_0RE0LC_1RF0RF_0LB0RG_---0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_169_01 : ~halts (TM_from_str "1RB1RF_1LC0RA_1LD0LC_0LE0RC_1LF0LF_0RB1LG_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LA_1RD0RC_0RE0LC_1RF0RF_0LB1RG_---1LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_169_02 : ~halts (TM_from_str "1RB1RF_1LC0RA_1LD0LC_0LE0RC_1LF1LC_0RB0LG_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LA_1RD0RC_0RE0LC_1RF1RC_0LB0RG_---0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_169_03 : ~halts (TM_from_str "1RB1RF_1LC0RA_1LD0LC_0LE0RC_1LF1LC_0RB1LG_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LA_1RD0RC_0RE0LC_1RF1RC_0LB1RG_---1LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_169_04 : ~halts (TM_from_str "1RB1RF_1LC0RA_1LD0LC_0LE0RG_1LF0LF_0RB0LG_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LA_1RD0RC_0RE0LG_1RF0RF_0LB0RG_---0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_169_05 : ~halts (TM_from_str "1RB1RF_1LC0RA_1LD0LC_0LE0RG_1LF1LC_0RB0LG_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LA_1RD0RC_0RE0LG_1RF1RC_0LB0RG_---0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_169_06 : ~halts (TM_from_str "1RB1RF_1LC0RA_1LE0LD_1LB0LF_1RB---_0RG1RB_1LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LA_1RE0RD_1RB0RF_1LB---_0LG1LB_1RD0LA") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_169_07 : ~halts (TM_from_str "1RB1RF_1LC0RA_1LE0LD_1LB1LD_1RB1LF_0RB0LG_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LA_1RE0RD_1RB1RD_1LB1RF_0LB0RG_---1LA") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_169_08 : ~halts (TM_from_str "1RB1RF_1LC0RA_1LE0LD_1LB1LD_1RB1LF_0RB0LG_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LA_1RE0RD_1RB1RD_1LB1RF_0LB0RG_---1LE") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_169_09 : ~halts (TM_from_str "1RB1RF_1LC0RA_1LE0RD_1LF1LE_0LD0RG_0RB0RG_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LA_1RE0LD_1RF1RE_0RD0LG_0LB0LG_---0RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_169_10 : ~halts (TM_from_str "1RB1RF_1LC0RA_1LF0RD_0LB1LE_1LD0LG_1RB0LC_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LA_1RF0LD_0RB1RE_1RD0RG_1LB0RC_0RF---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_169_11 : ~halts (TM_from_str "1RB1RF_1LC0RA_1LG0LD_1LE---_1RF0LB_1RG0RG_0RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LA_1RG0RD_1RE---_1LF0RB_1LG0LG_0LA0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_169_12 : ~halts (TM_from_str "1RB1RF_1LC0RA_1RD0LB_1LF1LE_0LD1LE_0RG0LB_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LA_1LD0RB_1RF1RE_0RD1RE_0LG0RB_---1LA") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_169_13 : ~halts (TM_from_str "1RB1RF_1LC0RA_1RF0LD_0LE1RG_0LB1LD_0LB0RB_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LA_1LF0RD_0RE1LG_0RB1RD_0RB0LB_---1LC") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_169_14 : ~halts (TM_from_str "1RB1RF_1LC0RB_1RD1RC_1LE0RG_0LA0LF_0LB0LE_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LB_1LD1LC_1RE0LG_0RA0RF_0RB0RE_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_169_15 : ~halts (TM_from_str "1RB1RF_1LC0RC_1LE0LD_1LB1LG_0RA1RB_0RE1RE_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LC_1RE0RD_1RB1RG_0LA1LB_0LE1LE_---0LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_169_16 : ~halts (TM_from_str "1RB1RF_1LC0RC_1RE0LD_1LE0LA_0RA1LC_0RG---_0RC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LC_1LE0RD_1RE0RA_0LA1RC_0LG---_0LC1LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_169_17 : ~halts (TM_from_str "1RB1RF_1LC0RE_0LD0LB_0LE0RC_1RA0LC_1LE0RG_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LE_0RD0RB_0RE0LC_1LA0RC_1RE0LG_1LE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_169_18 : ~halts (TM_from_str "1RB1RF_1LC0RE_0LD0LB_1RC0LE_1RA0LC_1LE0RG_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LE_0RD0RB_1LC0RE_1LA0RC_1RE0LG_1LE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_169_19 : ~halts (TM_from_str "1RB1RF_1LC0RE_0RA0LD_1LE0LB_0LC1RA_0LD0RG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LE_0LA0RD_1RE0RB_0RC1LA_0RD0LG_---0RE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_169_20 : ~halts (TM_from_str "1RB1RF_1LC0RE_0RA0LD_1LE0LB_0LC1RA_0LD0RG_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LE_0LA0RD_1RE0RB_0RC1LA_0RD0LG_---0LC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_169_21 : ~halts (TM_from_str "1RB1RF_1LC0RE_0RA0LD_1LE0LB_0LC1RA_0LD0RG_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LE_0LA0RD_1RE0RB_0RC1LA_0RD0LG_---0LD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_169_22 : ~halts (TM_from_str "1RB1RF_1LC0RE_0RA0LD_1LE0LB_0LC1RA_0LD0RG_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LE_0LA0RD_1RE0RB_0RC1LA_0RD0LG_---1RE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_169_23 : ~halts (TM_from_str "1RB1RF_1LC0RE_0RA0LD_1LE0LB_0LC1RA_0LD0RG_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LE_0LA0RD_1RE0RB_0RC1LA_0RD0LG_---1LC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_169_24 : ~halts (TM_from_str "1RB1RF_1LC0RE_0RA0LD_1LE0LB_0LC1RA_1LG0RG_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LE_0LA0RD_1RE0RB_0RC1LA_1RG0LG_---1LC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
