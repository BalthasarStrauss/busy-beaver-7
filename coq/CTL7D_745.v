(* CTL7D_745.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 745) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_745_00 : ~halts (TM_from_str "1RB0RF_1RC0LB_0LD0RG_1LE1LD_0RF1RB_0RA1RF_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0RB_0RD0LG_1RE1RD_0LF1LB_0LA1LF_---1RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_745_01 : ~halts (TM_from_str "1RB0RF_1RC0LB_0LD0RG_1LE1LD_0RF1RB_0RA1RF_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0RB_0RD0LG_1RE1RD_0LF1LB_0LA1LF_---1LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_745_02 : ~halts (TM_from_str "1RB0RF_1RC0LB_0LD1LG_1LE1LD_1RA0LE_---0LA_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0RB_0RD1RG_1RE1RD_1LA0RE_---0RA_0LA1LG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_745_03 : ~halts (TM_from_str "1RB0RF_1RC0LB_0LD1LG_1LE1LD_1RA0LE_---1LB_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0RB_0RD1RG_1RE1RD_1LA0RE_---1RB_0LA1LG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_745_04 : ~halts (TM_from_str "1RB0RF_1RC0LB_0LD1RG_1LE1LD_0RF1RB_0RA1RF_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0RB_0RD1LG_1RE1RD_0LF1LB_0LA1LF_---1RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_745_05 : ~halts (TM_from_str "1RB0RF_1RC0LB_0LD1RG_1LE1LD_1RA0LE_---0LA_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0RB_0RD1LG_1RE1RD_1LA0RE_---0RA_0LA1LG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_745_06 : ~halts (TM_from_str "1RB0RF_1RC0LB_0LD1RG_1LE1LD_1RA0LE_---1LB_0RA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0RB_0RD1LG_1RE1RD_1LA0RE_---1RB_0LA1RA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_745_07 : ~halts (TM_from_str "1RB0RF_1RC0LB_0LD1RG_1LE1LD_1RA0LE_---1LB_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0RB_0RD1LG_1RE1RD_1LA0RE_---1RB_0LA1LG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_745_08 : ~halts (TM_from_str "1RB0RF_1RC0LB_1LC0LD_1RE1LA_0RA0RD_1RG1LD_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0RB_1RC0RD_1LE1RA_0LA0LD_1LG1RD_1RB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_745_09 : ~halts (TM_from_str "1RB0RF_1RC0LB_1LD---_1LE1LD_0RF0LG_1RA1LF_1RF0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0RB_1RD---_1RE1RD_0LF0RG_1LA1RF_1LF0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_745_10 : ~halts (TM_from_str "1RB0RF_1RC0LB_1LD0RE_0LE1LD_1RE1RA_1RG1LE_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0RB_1RD0LE_0RE1RD_1LE1LA_1LG1RE_1RA---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_745_11 : ~halts (TM_from_str "1RB0RF_1RC0LB_1LD1LC_---1LE_1RG0LF_1RC1RG_0LD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0RB_1RD1RC_---1RE_1LG0RF_1LC1LG_0RD1LA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_745_12 : ~halts (TM_from_str "1RB0RF_1RC0LB_1LD1LE_---1LB_1RA0RC_1RE1RG_0RE1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0RB_1RD1RE_---1RB_1LA0LC_1LE1LG_0LE1LF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_745_13 : ~halts (TM_from_str "1RB0RF_1RC0LC_0LD0RF_1LA1LE_---0LD_1LG1RF_0LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0RC_0RD0LF_1RA1RE_---0RD_1RG1LF_0RA0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_745_14 : ~halts (TM_from_str "1RB0RF_1RC0LC_0RD0LE_1LE1RG_0LF---_0LB1LF_0RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0RC_0LD0RE_1RE1LG_0RF---_0RB1RF_0LA0LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_745_15 : ~halts (TM_from_str "1RB0RF_1RC0LC_1LD1RA_1LE0LD_1LB1LG_0RE---_0LF0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0RC_1RD1LA_1RE0RD_1RB1RG_0LE---_0RF0LD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_745_16 : ~halts (TM_from_str "1RB0RF_1RC0LC_1LD1RG_0LA1LE_0RE1RF_0LC0LB_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0RC_1RD1LG_0RA1RE_0LE1LF_0RC0RB_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_745_17 : ~halts (TM_from_str "1RB0RF_1RC0LC_1RD0LG_1RE0RG_1LF---_0LE0LB_1RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0RC_1LD0RG_1LE0LG_1RF---_0RE0RB_1LA1RG") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_745_18 : ~halts (TM_from_str "1RB0RF_1RC0LD_0LD0RE_1LB0LC_1LF0RA_1LG---_0RB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0RD_0RD0LE_1RB0RC_1RF0LA_1RG---_0LB0RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_745_19 : ~halts (TM_from_str "1RB0RF_1RC0LD_1LB0RE_---0LE_1RF0LA_1LG0RF_0LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0RD_1RB0LE_---0RE_1LF0RA_1RG0LF_0RA0RC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_745_20 : ~halts (TM_from_str "1RB0RF_1RC0LD_1LD1RB_0LF1LE_---0LF_1RG1LG_1RA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0RD_1RD1LB_0RF1RE_---0RF_1LG1RG_1LA1RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_745_21 : ~halts (TM_from_str "1RB0RF_1RC0LD_1RD0LE_1LC0RE_1RA0LC_1RG---_0LB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0RD_1LD0RE_1RC0LE_1LA0RC_1LG---_0RB1RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_745_22 : ~halts (TM_from_str "1RB0RF_1RC0LE_0LD1LE_1RB1LD_1RA1LC_1RB1RG_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0RE_0RD1RE_1LB1RD_1LA1RC_1LB1LG_---1LF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_745_23 : ~halts (TM_from_str "1RB0RF_1RC0LE_0RD0LA_1RE1RF_1LB0LB_1RA1LG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0RE_0LD0RA_1LE1LF_1RB0RB_1LA1RG_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_745_24 : ~halts (TM_from_str "1RB0RF_1RC0LE_0RD1LE_1LB1RF_1LF0LB_1RA0RG_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0RE_0LD1RE_1RB1LF_1RF0RB_1LA0LG_---0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
