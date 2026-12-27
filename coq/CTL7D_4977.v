(* CTL7D_4977.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4977) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4977_00 : ~halts (TM_from_str "1RB0RG_0RC0RA_1LC1RD_---1LE_1RB0LF_1LE0LE_0LF0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0LA_1RC1LD_---1RE_1LB0RF_1RE0RE_0RF0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4977_01 : ~halts (TM_from_str "1RB0RG_0RC1LD_1LA1RC_---0LE_0LF0LB_0RA0RG_1LE1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1RD_1RA1LC_---0RE_0RF0RB_0LA0LG_1RE1LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4977_02 : ~halts (TM_from_str "1RB0RG_0RC1RA_0LD0RD_1LE1RB_0LF1LF_1LA0RG_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1LA_0RD0LD_1RE1LB_0RF1RF_1RA0LG_---0RD") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4977_03 : ~halts (TM_from_str "1RB0RG_0RC1RB_1RD0RF_1LE1RA_1LF0LF_1LC0LE_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1LB_1LD0LF_1RE1LA_1RF0RF_1RC0RE_0LF---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4977_04 : ~halts (TM_from_str "1RB0RG_0RC1RF_1LC0LD_0RE0LA_1RB1LG_---1RA_0LE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1LF_1RC0RD_0LE0RA_1LB1RG_---1LA_0RE1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4977_05 : ~halts (TM_from_str "1RB0RG_1LC0LA_1RE0LD_1LB1LD_0RF1RE_---1RA_1LD0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0RA_1LE0RD_1RB1RD_0LF1LE_---1LA_1RD0LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4977_06 : ~halts (TM_from_str "1RB0RG_1LC0LA_1RE0LD_1LB1LD_0RF1RE_---1RA_1RD0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0RA_1LE0RD_1RB1RD_0LF1LE_---1LA_1LD0LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4977_07 : ~halts (TM_from_str "1RB0RG_1LC0LB_1LD0LB_1RE0LC_0RF0RD_0RA0RF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0RB_1RD0RB_1LE0RC_0LF0LD_0LA0LF_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4977_08 : ~halts (TM_from_str "1RB0RG_1LC0LB_1RE1RD_1RA1LB_1RG0RF_0RG---_0LC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0RB_1LE1LD_1LA1RB_1LG0LF_0LG---_0RC0LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4977_09 : ~halts (TM_from_str "1RB0RG_1LC0LD_1LD0LC_1RE1RD_1RA0LF_1LC1LE_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0RD_1RD0RC_1LE1LD_1LA0RF_1RC1RE_0LE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4977_10 : ~halts (TM_from_str "1RB0RG_1LC0RA_1RE0LD_0LC1LB_1RF1RD_1RA---_0LF1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LA_1LE0RD_0RC1RB_1LF1LD_1LA---_0RF1LF") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4977_11 : ~halts (TM_from_str "1RB0RG_1LC0RB_1LF0LD_1LE0RD_0LC---_1RA0LF_1LA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LB_1RF0RD_1RE0LD_0RC---_1LA0RF_1RA1RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4977_12 : ~halts (TM_from_str "1RB0RG_1LC0RD_0RG0LD_1RE0LC_1RF0LC_0RA1LC_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LD_0LG0RD_1LE0RC_1LF0RC_0LA1RC_0RE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4977_13 : ~halts (TM_from_str "1RB0RG_1LC0RD_1LE0LD_1RA1LC_1RA1LF_---1LB_1LG0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LD_1RE0RD_1LA1RC_1LA1RF_---1RB_1RG0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4977_14 : ~halts (TM_from_str "1RB0RG_1LC0RD_1RF0LD_1RE0LC_1RF0LC_0RA1LC_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LD_1LF0RD_1LE0RC_1LF0RC_0LA1RC_0RE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4977_15 : ~halts (TM_from_str "1RB0RG_1LC0RE_1LD0LD_1RA0LC_0RF1RD_0LB0LC_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LE_1RD0RD_1LA0RC_0LF1LD_0RB0RC_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4977_16 : ~halts (TM_from_str "1RB0RG_1LC0RE_1LD0LD_1RA0LG_1LF---_1RA1RF_1RF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LE_1RD0RD_1LA0RG_1RF---_1LA1LF_1LF0RC") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4977_17 : ~halts (TM_from_str "1RB0RG_1LC0RF_1LD0LC_1RE0LC_1RD0RA_1RG---_1LE0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LF_1RD0RC_1LE0RC_1LD0LA_1LG---_1RE0LC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4977_18 : ~halts (TM_from_str "1RB0RG_1LC0RF_1RD0LD_0RB1LE_0LA0LC_1RD1RA_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LF_1LD0RD_0LB1RE_0RA0RC_1LD1LA_1RC---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4977_19 : ~halts (TM_from_str "1RB0RG_1LC0RG_1LD0LC_0RE0LA_1LG1RF_1RE---_1RB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LG_1RD0RC_0LE0RA_1RG1LF_1LE---_1LB1RG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4977_20 : ~halts (TM_from_str "1RB0RG_1LC0RG_1LD0LC_1RE0LA_0RG1RF_1RE---_1RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LG_1RD0RC_1LE0RA_0LG1LF_1LE---_1LB0RD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4977_21 : ~halts (TM_from_str "1RB0RG_1LC0RG_1LD0LC_1RE0LG_1LG1RF_1RE---_1RB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LG_1RD0RC_1LE0RG_1RG1LF_1LE---_1LB1RA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4977_22 : ~halts (TM_from_str "1RB0RG_1LC1LD_1LF0LD_0LE0RD_0LB---_0LG0LD_0RG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1RD_1RF0RD_0RE0LD_0RB---_0RG0RD_0LG1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4977_23 : ~halts (TM_from_str "1RB0RG_1LC1LF_1LF1LD_1LE---_1RB1LB_0RA0LC_1RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1RF_1RF1RD_1RE---_1LB1RB_0LA0RC_1LA1LF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4977_24 : ~halts (TM_from_str "1RB0RG_1LC1RA_1LD0LC_1LE1LD_0LF0LE_1RA---_1RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LA_1RD0RC_1RE1RD_0RF0RE_1LA---_1LA0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
