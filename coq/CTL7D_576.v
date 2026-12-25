(* CTL7D_576.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 576) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_576_00 : ~halts (TM_from_str "1RB0RC_1LC1RF_1RA0LD_1RE0LE_1RB0LB_0RG---_1LG1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LF_1LA0RD_1LE0RE_1LB0RB_0LG---_1RG1LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_576_01 : ~halts (TM_from_str "1RB0RC_1LC1RF_1RD0LC_1LE---_0LF1LE_1RA0LG_0RE0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LF_1LD0RC_1RE---_0RF1RE_1LA0RG_0LE0LG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_576_02 : ~halts (TM_from_str "1RB0RC_1LC1RF_1RD0LC_1LE1RG_0RF0LE_1RA---_0LB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LF_1LD0RC_1RE1LG_0LF0RE_1LA---_0RB1LG") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_576_03 : ~halts (TM_from_str "1RB0RC_1LC1RF_1RD0LC_1LE1RG_0RF0LE_1RA---_1RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LF_1LD0RC_1RE1LG_0LF0RE_1LA---_1LA1LG") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_576_04 : ~halts (TM_from_str "1RB0RC_1LC1RF_1RE0LD_1LB0LC_1RC0RA_1RD0LG_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LF_1LE0RD_1RB0RC_1LC0LA_1LD0RG_---1RF") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_576_05 : ~halts (TM_from_str "1RB0RC_1LC1RF_1RE0LD_1LB0LD_0LB0RA_1RC0LG_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LF_1LE0RD_1RB0RD_0RB0LA_1LC0RG_---1RF") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_576_06 : ~halts (TM_from_str "1RB0RC_1LC1RF_1RE0LD_1LB0LD_1RC0RA_1RC0LG_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LF_1LE0RD_1RB0RD_1LC0LA_1LC0RG_---1RF") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_576_07 : ~halts (TM_from_str "1RB0RC_1LC1RF_1RE0LD_1LB0LD_1RC0RA_1RD0LG_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LF_1LE0RD_1RB0RD_1LC0LA_1LD0RG_---1RF") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_576_08 : ~halts (TM_from_str "1RB0RC_1LC1RG_0LD0LC_1RC0LE_1RF0RG_1RE1RD_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LG_0RD0RC_1LC0RE_1LF0LG_1LE1LD_1LA---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_576_09 : ~halts (TM_from_str "1RB0RC_1LC1RG_0LF1RD_---1RE_1LF0RA_0LA0RG_0LE1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LG_0RF1LD_---1LE_1RF0LA_0RA0LG_0RE1RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_576_10 : ~halts (TM_from_str "1RB0RC_1LC1RG_0RD0LD_1RE0LF_1RA1LA_1RD0LE_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LG_0LD0RD_1LE0RF_1LA1RA_1LD0RE_0RD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_576_11 : ~halts (TM_from_str "1RB0RC_1LC1RG_0RE1RD_1RA0LE_1RB1LF_1LD1LE_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LG_0LE1LD_1LA0RE_1LB1RF_1RD1RE_---0LF") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_576_12 : ~halts (TM_from_str "1RB0RC_1LC1RG_0RF0LD_0LE1LD_1LF1LA_1RA1LF_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LG_0LF0RD_0RE1RD_1RF1RA_1LA1RF_0LE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_576_13 : ~halts (TM_from_str "1RB0RC_1LC1RG_0RF0LD_0RD1LE_0LB---_1RA1RC_1LG0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LG_0LF0RD_0LD1RE_0RB---_1LA1LC_1RG0RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_576_14 : ~halts (TM_from_str "1RB0RC_1LC1RG_0RF0LD_0RD1LE_0LB0LE_1RA1RC_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LG_0LF0RD_0LD1RE_0RB0RE_1LA1LC_1RE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_576_15 : ~halts (TM_from_str "1RB0RC_1LC1RG_1LD0LC_1LE0LC_0RF1RE_0RA1RA_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LG_1RD0RC_1RE0RC_0LF1LE_0LA1LA_1RF---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_576_16 : ~halts (TM_from_str "1RB0RC_1LC1RG_1LD0LC_1RE0LC_0RF0RD_1RA0RA_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LG_1RD0RC_1LE0RC_0LF0LD_1LA0LA_1RD---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_576_17 : ~halts (TM_from_str "1RB0RC_1LC1RG_1LD1RA_1LE1LA_0LA0RF_---0LD_0RE1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LG_1RD1LA_1RE1RA_0RA0LF_---0RD_0LE1LC") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_576_18 : ~halts (TM_from_str "1RB0RC_1LC1RG_1LE1LD_1RE1LB_1RB0LF_---1LC_0LG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LG_1RE1RD_1LE1RB_1LB0RF_---1RC_0RG0LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_576_19 : ~halts (TM_from_str "1RB0RC_1LC1RG_1RA0LD_0RE0LF_1LF1RF_1RE0LB_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LG_1LA0RD_0LE0RF_1RF1LF_1LE0RB_0LF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_576_20 : ~halts (TM_from_str "1RB0RC_1LC1RG_1RA0LD_1LE1LF_0RF0LB_0LD0RB_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LG_1LA0RD_1RE1RF_0LF0RB_0RD0LB_0LF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_576_21 : ~halts (TM_from_str "1RB0RC_1LC1RG_1RD0LB_0RE0LD_0RF1RB_1RA---_0RE1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LG_1LD0RB_0LE0RD_0LF1LB_1LA---_0LE1RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_576_22 : ~halts (TM_from_str "1RB0RC_1LC1RG_1RD0LB_0RE0LD_0RF1RB_1RA---_0RE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LG_1LD0RB_0LE0RD_0LF1LB_1LA---_0LE1LG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_576_23 : ~halts (TM_from_str "1RB0RC_1LC1RG_1RD1LB_1LD0RE_---0RF_1LA1RG_0RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LG_1LD1RB_1RD0LE_---0LF_1RA1LG_0LA0RC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_576_24 : ~halts (TM_from_str "1RB0RC_1LC1RG_1RE0LD_0LC0LB_0RD0RF_1RA1RF_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LG_1LE0RD_0RC0RB_0LD0LF_1LA1LF_0LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
