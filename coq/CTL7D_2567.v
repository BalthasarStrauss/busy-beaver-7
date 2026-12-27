(* CTL7D_2567.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2567) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2567_00 : ~halts (TM_from_str "1RB0RB_0RC0LE_1LD0RA_1LA---_0LF1RB_1LG1LC_0LB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC0RE_1RD0LA_1RA---_0RF1LB_1RG1RC_0RB0RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2567_01 : ~halts (TM_from_str "1RB0RB_0RC0RE_0LD0RA_1LE0LF_1RC1LD_0LG---_1LE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC0LE_0RD0LA_1RE0RF_1LC1RD_0RG---_1RE0RD") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2567_02 : ~halts (TM_from_str "1RB0RB_1LC0LD_0RE1LA_1LE1RE_0LB1RF_0RA1RG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0RD_0LE1RA_1RE1LE_0RB1LF_0LA1LG_0LC---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2567_03 : ~halts (TM_from_str "1RB0RB_1LC0LE_0RD0LB_1RG1RA_1LB1RF_0RE0RD_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0RE_0LD0RB_1LG1LA_1RB1LF_0LE0LD_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2567_04 : ~halts (TM_from_str "1RB0RB_1LC0LF_0LC0LD_1RE0LF_0RA0RG_1RD0LD_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0RF_0RC0RD_1LE0RF_0LA0LG_1LD0RD_0RE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2567_05 : ~halts (TM_from_str "1RB0RB_1LC0LF_0LD0LC_1RE0RB_0RD1RB_1RG1RF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0RF_0RD0RC_1LE0LB_0LD1LB_1LG1LF_1LA---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2567_06 : ~halts (TM_from_str "1RB0RB_1LC0LF_0RD1LB_1RG1RE_0RC0LF_1LE0RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0RF_0LD1RB_1LG1LE_0LC0RF_1RE0LG_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2567_07 : ~halts (TM_from_str "1RB0RB_1LC0RA_1RA1RD_1LF1LE_1RB0LD_1LB0LG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0LA_1LA1LD_1RF1RE_1LB0RD_1RB0RG_0RE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2567_08 : ~halts (TM_from_str "1RB0RB_1LC0RE_0LD1LD_1RB1LF_0RG1RA_0LA1LC_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0LE_0RD1RD_1LB1RF_0LG1LA_0RA1RC_---0RF") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2567_09 : ~halts (TM_from_str "1RB0RB_1LC0RE_1RA1LD_0LC1LF_0RG1LD_0RG1LC_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0LE_1LA1RD_0RC1RF_0LG1RD_0LG1RC_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2567_10 : ~halts (TM_from_str "1RB0RB_1LC1LC_0LD0LC_0RE0LB_1RF1RC_0RA1RG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1RC_0RD0RC_0LE0RB_1LF1LC_0LA1LG_0LE---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2567_11 : ~halts (TM_from_str "1RB0RB_1LC1RB_1RA1LD_0LE1LF_1LC0LE_1LG0LC_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LB_1LA1RD_0RE1RF_1RC0RE_1RG0RC_---0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2567_12 : ~halts (TM_from_str "1RB0RB_1LC1RD_1LG1RD_0RB1LE_---0LF_1RD0LD_0LF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LD_1RG1LD_0LB1RE_---0RF_1LD0RD_0RF0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2567_13 : ~halts (TM_from_str "1RB0RB_1LC1RD_1RA1LB_0RF0LE_---0LF_1RG0LC_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LD_1LA1RB_0LF0RE_---0RF_1LG0RC_1LC---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2567_14 : ~halts (TM_from_str "1RB0RB_1LC1RE_0LA0LD_1RE0LE_0RB0LF_0LG0RF_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LE_0RA0RD_1LE0RE_0LB0RF_0RG0LF_1LB---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2567_15 : ~halts (TM_from_str "1RB0RB_1LC1RE_0LA0LD_1RE0LE_0RB1LF_---1RG_1LC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LE_0RA0RD_1LE0RE_0LB1RF_---1LG_1RC0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2567_16 : ~halts (TM_from_str "1RB0RB_1LC1RE_0LA1LD_0RB1RB_0RB1LF_---0LG_1LD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LE_0RA1RD_0LB1LB_0LB1RF_---0RG_1RD0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2567_17 : ~halts (TM_from_str "1RB0RB_1LC1RE_1LD1LC_0RB0LF_---1RA_0LD1RG_0RF1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LE_1RD1RC_0LB0RF_---1LA_0RD1LG_0LF1LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2567_18 : ~halts (TM_from_str "1RB0RB_1LC1RF_1LE0LD_1LC0LC_1LF0RG_1RA0RE_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LF_1RE0RD_1RC0RC_1RF0LG_1LA0LE_---1LB") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2567_19 : ~halts (TM_from_str "1RB0RB_1LC1RG_0LA0LD_1RE0LG_1RF1RB_---1LA_0RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LG_0RA0RD_1LE0RG_1LF1LB_---1RA_0LB0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2567_20 : ~halts (TM_from_str "1RB0RB_1RC0LB_1RD1RF_1LE1RG_1LF0LE_0LA1LA_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC0RB_1LD1LF_1RE1LG_1RF0RE_0RA1RA_0LF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2567_21 : ~halts (TM_from_str "1RB0RB_1RC0LC_1RD1LG_1LE0LA_0LB1LF_0LE1LE_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC0RC_1LD1RG_1RE0RA_0RB1RF_0RE1RE_---0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2567_22 : ~halts (TM_from_str "1RB0RB_1RC1RG_1LD---_0LE0LD_1RE1LF_1LD1RA_0RF1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC1LG_1RD---_0RE0RD_1LE1RF_1RD1LA_0LF1LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2567_23 : ~halts (TM_from_str "1RB0RC_0LB1LC_0LD1LC_1RE0LE_1RF0LG_1RB1LG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RB1RC_0RD1RC_1LE0RE_1LF0RG_1LB1RG_---0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2567_24 : ~halts (TM_from_str "1RB0RC_0LC0RF_1RA0LD_1LC0LE_1LD1LD_1RG---_1LD0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC0LF_1LA0RD_1RC0RE_1RD1RD_1LG---_1RD0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
