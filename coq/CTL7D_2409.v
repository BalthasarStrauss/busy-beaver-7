(* CTL7D_2409.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2409) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2409_00 : ~halts (TM_from_str "1RB0RC_1RC0RG_0LD1RE_1LA0LC_0LF0RA_---1RG_1LD0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC0LG_0RD1LE_1RA0RC_0RF0LA_---1LG_1RD0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2409_01 : ~halts (TM_from_str "1RB0RD_0LC---_---1RD_1LE1RG_0LA0LF_1RG0LG_0RD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0RC---_---1LD_1RE1LG_0RA0RF_1LG0RG_0LD0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2409_02 : ~halts (TM_from_str "1RB0RD_0LC0RD_1LA1LB_1RE1RG_---1RF_1RA1LB_1LF0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0RC0LD_1RA1RB_1LE1LG_---1LF_1LA1RB_1RF0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2409_03 : ~halts (TM_from_str "1RB0RD_0LC0RF_0LD1LC_0RE0LD_0LF0RB_1RG0LC_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0RC0LF_0RD1RC_0LE0RD_0RF0LB_1LG0RC_1LA---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2409_04 : ~halts (TM_from_str "1RB0RD_0LC0RF_1LD1LC_0LE0LC_1LA1RG_0RA---_1LG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0RC0LF_1RD1RC_0RE0RC_1RA1LG_0LA---_1RG0LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2409_05 : ~halts (TM_from_str "1RB0RD_0LC0RG_1LD1LC_1RE0LF_---0RF_1RG1LD_1LC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0RC0LG_1RD1RC_1LE0RF_---0LF_1LG1RD_1RC0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2409_06 : ~halts (TM_from_str "1RB0RD_0RC0LE_1LD1RC_1RB1LB_0LG1LF_0LA1LD_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC0RE_1RD1LC_1LB1RB_0RG1RF_0RA1RD_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2409_07 : ~halts (TM_from_str "1RB0RD_0RC0RF_1LD1LE_0LE0RE_1RF0LC_0RA1RG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC0LF_1RD1RE_0RE0LE_1LF0RC_0LA1LG_0RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2409_08 : ~halts (TM_from_str "1RB0RD_0RC1LE_0LD1RF_1LE0LB_1RC1LD_0RA1RG_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC1RE_0RD1LF_1RE0RB_1LC1RD_0LA1LG_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2409_09 : ~halts (TM_from_str "1RB0RD_1LB0LC_0LD0LG_1LE0LG_1RE0RF_0RA1RF_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RB0RC_0RD0RG_1RE0RG_1LE0LF_0LA1LF_1RC---") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2409_10 : ~halts (TM_from_str "1RB0RD_1LB0LC_1LD1LC_1RE0LE_1RB0RF_0RG1RA_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RB0RC_1RD1RC_1LE0RE_1LB0LF_0LG1LA_---1LE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2409_11 : ~halts (TM_from_str "1RB0RD_1LC---_---0LD_1RE0LE_1RF1LC_1LG0LA_1RE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC---_---0RD_1LE0RE_1LF1RC_1RG0RA_1LE1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2409_12 : ~halts (TM_from_str "1RB0RD_1LC---_1RD0LC_1LE1LD_1RG0LF_1LD0LE_1LE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC---_1LD0RC_1RE1RD_1LG0RF_1RD0RE_1RE0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2409_13 : ~halts (TM_from_str "1RB0RD_1LC0LD_1RA1LD_1LE0RG_0LF---_0RF1LB_1RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0RD_1LA1RD_1RE0LG_0RF---_0LF1RB_1LA0RB") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2409_14 : ~halts (TM_from_str "1RB0RD_1LC0LE_0LD1LD_1RE1RG_0RF1RA_0RB0LB_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0RE_0RD1RD_1LE1LG_0LF1LA_0LB0RB_---0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2409_15 : ~halts (TM_from_str "1RB0RD_1LC0LE_1RD0LB_1RA0RC_1LF1LB_---0LG_0LB0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0RE_1LD0RB_1LA0LC_1RF1RB_---0RG_0RB0LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2409_16 : ~halts (TM_from_str "1RB0RD_1LC0RA_1LD1LC_1RE0LF_0RB0RD_1LG---_0LD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LA_1RD1RC_1LE0RF_0LB0LD_1RG---_0RD0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2409_17 : ~halts (TM_from_str "1RB0RD_1LC0RE_1LD0LD_1RA0LC_1RF1RD_1RD0RG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LE_1RD0RD_1LA0RC_1LF1LD_1LD0LG_0RE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2409_18 : ~halts (TM_from_str "1RB0RD_1LC0RG_1LE0LD_1LC0RE_1RA0LF_1LD---_0LE1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LG_1RE0RD_1RC0LE_1LA0RF_1RD---_0RE1RA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2409_19 : ~halts (TM_from_str "1RB0RD_1LC1LC_1RF1LD_1LE0LB_1RF1RB_---1RG_0RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1RC_1LF1RD_1RE0RB_1LF1LB_---1LG_0LA1LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2409_20 : ~halts (TM_from_str "1RB0RD_1LC1RE_1LD0LD_1RA0LC_0RF0RG_0LD0RA_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LE_1RD0RD_1LA0RC_0LF0LG_0RD0LA_0RA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2409_21 : ~halts (TM_from_str "1RB0RD_1LC1RG_1RA1LB_0RC1RE_1RD1LF_---1RA_0RE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LG_1LA1RB_0LC1LE_1LD1RF_---1LA_0LE0RC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2409_22 : ~halts (TM_from_str "1RB0RD_1RC0LG_0LA0RB_0RE---_1RF1RA_1LG0LE_1LB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0RG_0RA0LB_0LE---_1LF1LA_1RG0RE_1RB0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2409_23 : ~halts (TM_from_str "1RB0RD_1RC0RF_1LA0RG_1LF0LE_1LD1RC_1RB0LD_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0LF_1RA0LG_1RF0RE_1RD1LC_1LB0RD_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2409_24 : ~halts (TM_from_str "1RB0RD_1RC1RB_1LD0RF_1RA0LE_1LD0LD_0RG---_1LF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1LB_1RD0LF_1LA0RE_1RD0RD_0LG---_1RF0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
