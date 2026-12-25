(* CTL7D_567.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 567) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_567_00 : ~halts (TM_from_str "1RB0RC_1LC0LE_1LD0LD_1RE0LC_1RB0RF_1RG---_0LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0RE_1RD0RD_1LE0RC_1LB0LF_1LG---_0RG1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_567_01 : ~halts (TM_from_str "1RB0RC_1LC0LE_1RA0RD_0RE0LD_1LF0LE_0LB1LG_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0RE_1LA0LD_0LE0RD_1RF0RE_0RB1RG_1RB---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_567_02 : ~halts (TM_from_str "1RB0RC_1LC0LE_1RA1LD_0LC0LF_1LA1RC_1LG0LB_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0RE_1LA1RD_0RC0RF_1RA1LC_1RG0RB_---1RF") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_567_03 : ~halts (TM_from_str "1RB0RC_1LC0LE_1RD0LB_1RG0LE_1LB0RF_1RA1LD_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0RE_1LD0RB_1LG0RE_1RB0LF_1LA1RD_---0LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_567_04 : ~halts (TM_from_str "1RB0RC_1LC0LF_0LE0LD_1LE1RD_1RA0LB_1LG0RE_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0RF_0RE0RD_1RE1LD_1LA0RB_1RG0LE_---1RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_567_05 : ~halts (TM_from_str "1RB0RC_1LC0LF_0RD0LB_1RF1LE_1RA---_1LB0RG_1RB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0RF_0LD0RB_1LF1RE_1LA---_1RB0LG_1LB0LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_567_06 : ~halts (TM_from_str "1RB0RC_1LC0LF_0RF0LD_1RE0LC_0LB0LE_1LE1RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0RF_0LF0RD_1LE0RC_0RB0RE_1RE1LG_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_567_07 : ~halts (TM_from_str "1RB0RC_1LC0LF_1RA0LD_1RE0LB_0LB1RG_1RA0RD_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0RF_1LA0RD_1LE0RB_0RB1LG_1LA0LD_0LC---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_567_08 : ~halts (TM_from_str "1RB0RC_1LC0LF_1RD0LB_1LA0RE_1RA1RG_1LB0LF_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0RF_1LD0RB_1RA0LE_1LA1LG_1RB0RF_0LD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 3)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_567_09 : ~halts (TM_from_str "1RB0RC_1LC0LF_1RD0LB_1RA1RE_0RC0RG_1LB1LB_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0RF_1LD0RB_1LA1LE_0LC0LG_1RB1RB_1RD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_567_10 : ~halts (TM_from_str "1RB0RC_1LC0LF_1RD0LB_1RA1RE_0RC1RG_1LB1LB_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0RF_1LD0RB_1LA1LE_0LC1LG_1RB1RB_0RD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_567_11 : ~halts (TM_from_str "1RB0RC_1LC0LF_1RD0LB_1RA1RE_1RC1RG_1RF1LB_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0RF_1LD0RB_1LA1LE_1LC1LG_1LF1RB_0LC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_567_12 : ~halts (TM_from_str "1RB0RC_1LC0LF_1RD0LD_1LE1LG_0RB0LB_1RF0RA_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0RF_1LD0RD_1RE1RG_0LB0RB_1LF0LA_---1LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_567_13 : ~halts (TM_from_str "1RB0RC_1LC0LF_1RE0LD_1LB1LG_1RA0RA_1RD1LD_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0RF_1LE0RD_1RB1RG_1LA0LA_1LD1RD_1RA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_567_14 : ~halts (TM_from_str "1RB0RC_1LC0LF_1RE1LD_0LC1LG_0RA0LB_0LA0RF_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0RF_1LE1RD_0RC1RG_0LA0RB_0RA0LF_---1RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_567_15 : ~halts (TM_from_str "1RB0RC_1LC0LF_1RG0LD_1LE1LF_0RF0LC_0LC1RE_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0RF_1LG0RD_1RE1RF_0LF0RC_0RC1LE_1LA---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_567_16 : ~halts (TM_from_str "1RB0RC_1LC0LG_0LD0LC_0RE0LB_1RF---_0RA1RD_0RB1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0RG_0RD0RC_0LE0RB_1LF---_0LA1LD_0LB1RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_567_17 : ~halts (TM_from_str "1RB0RC_1LC0LG_0RD0LD_1RE1RF_1RA1LA_0LB---_1RD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0RG_0LD0RD_1LE1LF_1LA1RA_0RB---_1LD0RE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_567_18 : ~halts (TM_from_str "1RB0RC_1LC0LG_0RD1LB_0RA0LE_0RF1RD_1RE---_0LB1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0RG_0LD1RB_0LA0RE_0LF1LD_1LE---_0RB1RB") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_567_19 : ~halts (TM_from_str "1RB0RC_1LC0LG_0RE0RD_1RE0LB_0RA1LF_1LG---_0LD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0RG_0LE0LD_1LE0RB_0LA1RF_1RG---_0RD1RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_567_20 : ~halts (TM_from_str "1RB0RC_1LC0LG_1RA1RD_---1RE_0RF1RC_1LF0LB_1RB1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0RG_1LA1LD_---1LE_0LF1LC_1RF0RB_1LB1LF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_567_21 : ~halts (TM_from_str "1RB0RC_1LC0LG_1RD0LB_0RA0LE_---1LF_0LD1LA_0LC1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0RG_1LD0RB_0LA0RE_---1RF_0RD1RA_0RC1LC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_567_22 : ~halts (TM_from_str "1RB0RC_1LC0LG_1RD1RA_0RE0LG_1LF---_1LG0RC_1RF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0RG_1LD1LA_0LE0RG_1RF---_1RG0LC_1LF0RD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_567_23 : ~halts (TM_from_str "1RB0RC_1LC0RA_0LF0LD_1LE---_1LA0LG_1LA0RG_1LF1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LA_0RF0RD_1RE---_1RA0RG_1RA0LG_1RF1RB") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_567_24 : ~halts (TM_from_str "1RB0RC_1LC0RA_0RD0LD_1RE1LG_1LF---_1RA0LF_0RC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LA_0LD0RD_1LE1RG_1RF---_1LA0RF_0LC1RG") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
