(* CTL7D_4149.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4149) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4149_00 : ~halts (TM_from_str "1RB1RE_0LC1LB_1RE1LD_1LC1LG_1RA0LF_1LB1LE_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC1RB_1LE1RD_1RC1RG_1LA0RF_1RB1RE_---0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4149_01 : ~halts (TM_from_str "1RB1RE_0LC1LC_0LD1LC_1RE0LE_1RF0LG_1LC1LG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC1RC_0RD1RC_1LE0RE_1LF0RG_1RC1RG_---0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4149_02 : ~halts (TM_from_str "1RB1RE_0LC1LE_1LD1LC_1RA0LD_0RG0RF_1LC0RC_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC1RE_1RD1RC_1LA0RD_0LG0LF_1RC0LC_1LF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4149_03 : ~halts (TM_from_str "1RB1RE_0RC---_1LD1RG_1LE0LA_0RD0LF_0LG0LE_0RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC---_1RD1LG_1RE0RA_0LD0RF_0RG0RE_0LA1LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4149_04 : ~halts (TM_from_str "1RB1RE_0RC0RA_1LD1RG_1LA1LF_---0LD_1RG0LG_0RD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0LA_1RD1LG_1RA1RF_---0RD_1LG0RG_0LD0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4149_05 : ~halts (TM_from_str "1RB1RE_0RC1RF_1LC1RD_1RA0LE_1RB0LD_0RE1RG_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC1LF_1RC1LD_1LA0RE_1LB0RD_0LE1LG_1LE---") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4149_06 : ~halts (TM_from_str "1RB1RE_0RC1RG_1LD0LB_1RA1LC_0RF0RA_1LG---_0LD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC1LG_1RD0RB_1LA1RC_0LF0LA_1RG---_0RD0RC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4149_07 : ~halts (TM_from_str "1RB1RE_1LC0LD_---1LD_1RE0LF_1RF0RA_1RB1LG_1LC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RD_---1RD_1LE0RF_1LF0LA_1LB1RG_1RC1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4149_08 : ~halts (TM_from_str "1RB1RE_1LC0LD_1RA1LD_1LC0LC_0RG1LF_0RA1RF_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RD_1LA1RD_1RC0RC_0LG1RF_0LA1LF_---0LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4149_09 : ~halts (TM_from_str "1RB1RE_1LC0RA_1LA0LD_1LE---_1LF0LB_1LC0LG_0RD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LA_1RA0RD_1RE---_1RF0RB_1RC0RG_0LD0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4149_10 : ~halts (TM_from_str "1RB1RE_1LC0RA_1LA0LD_1LE1LF_0RD0LB_1LG---_1LC1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LA_1RA0RD_1RE1RF_0LD0RB_1RG---_1RC1RE") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4149_11 : ~halts (TM_from_str "1RB1RE_1LC0RB_1LE1LD_1LA1LG_1RF0LF_0LB0RA_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LB_1RE1RD_1RA1RG_1LF0RF_0RB0LA_0LE---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4149_12 : ~halts (TM_from_str "1RB1RE_1LC0RC_1RA0LD_1LC0LF_1RC1RG_1LD1LD_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LC_1LA0RD_1RC0RF_1LC1LG_1RD1RD_0LC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4149_13 : ~halts (TM_from_str "1RB1RE_1LC0RD_---1LD_0LE1RG_1RF1LB_1RB0RA_0LC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LD_---1RD_0RE1LG_1LF1RB_1LB0LA_0RC0LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4149_14 : ~halts (TM_from_str "1RB1RE_1LC0RD_0RA0LD_1LB1LF_1RB1RF_0RC0RG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LD_0LA0RD_1RB1RF_1LB1LF_0LC0LG_0RD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4149_15 : ~halts (TM_from_str "1RB1RE_1LC0RD_0RA0LD_1LB1LF_1RG1RF_0RC---_1LA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LD_0LA0RD_1RB1RF_1LG1LF_0LC---_1RA0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4149_16 : ~halts (TM_from_str "1RB1RE_1LC0RF_1RD1LC_0RE1LE_1RA0LF_1RG0LD_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LF_1LD1RC_0LE1RE_1LA0RF_1LG0RD_1LE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4149_17 : ~halts (TM_from_str "1RB1RE_1LC1LA_0LD0LB_1LE1RD_0RF0RG_---1RD_1LB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RA_0RD0RB_1RE1LD_0LF0LG_---1LD_1RB1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4149_18 : ~halts (TM_from_str "1RB1RE_1LC1LA_1RD0LB_1LB1RD_1LE0RF_0RG1RA_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RA_1LD0RB_1RB1LD_1RE0LF_0LG1LA_---1RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4149_19 : ~halts (TM_from_str "1RB1RE_1LC1LB_1RD1RC_1LE1LG_0RA0LF_1LE0LF_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RB_1LD1LC_1RE1RG_0LA0RF_1RE0RF_---1RD") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4149_20 : ~halts (TM_from_str "1RB1RE_1LC1LD_0RA0LC_1RD1LB_---0RF_1RG1RF_1RC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RD_0LA0RC_1LD1RB_---0LF_1LG1LF_1LC0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4149_21 : ~halts (TM_from_str "1RB1RE_1LC1LD_1RA0LD_1RA1LB_---0RF_0LF1RG_0RC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RD_1LA0RD_1LA1RB_---0LF_0RF1LG_0LC1LB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4149_22 : ~halts (TM_from_str "1RB1RE_1LC1LG_1RE1LD_1LE---_1RF0RA_1RG0LB_1LB1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RG_1LE1RD_1RE---_1LF0LA_1LG0RB_1RB1LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4149_23 : ~halts (TM_from_str "1RB1RE_1LC1RB_0LG1LD_0RA0LF_1LF1RA_---0RB_0LD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LB_0RG1RD_0LA0RF_1RF1LA_---0LB_0RD1RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4149_24 : ~halts (TM_from_str "1RB1RE_1LC1RF_1RE1LD_0LC1LB_0RA0LF_---0RG_1LD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LF_1LE1RD_0RC1RB_0LA0RF_---0LG_1RD0RD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
