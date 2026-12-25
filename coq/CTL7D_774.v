(* CTL7D_774.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 774) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_774_00 : ~halts (TM_from_str "1RB0RG_1LC0RE_1LE0LD_0LB1LD_0LF1RF_0RA0RD_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LE_1RE0RD_0RB1RD_0RF1LF_0LA0LD_---0RF") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_774_01 : ~halts (TM_from_str "1RB0RG_1LC0RE_1LE0LD_0LB1LD_0LF1RF_0RA0RD_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LE_1RE0RD_0RB1RD_0RF1LF_0LA0LD_---1LB") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_774_02 : ~halts (TM_from_str "1RB0RG_1LC0RE_1LE0LD_1LC1LC_1RF0LC_1RA1RF_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LE_1RE0RD_1RC1RC_1LF0RC_1LA1LF_0LC---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_774_03 : ~halts (TM_from_str "1RB0RG_1LC0RE_1RD0LD_1RA0LC_0RF0LC_1LG0LD_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LE_1LD0RD_1LA0RC_0LF0RC_1RG0RD_0LE---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_774_04 : ~halts (TM_from_str "1RB0RG_1LC0RE_1RD0LD_1RA0LC_0RF0LE_0LC0LD_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LE_1LD0RD_1LA0RC_0LF0RE_0RC0RD_0LE---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_774_05 : ~halts (TM_from_str "1RB0RG_1LC0RE_1RD0LD_1RA0LC_0RF1RD_0LC0LD_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LE_1LD0RD_1LA0RC_0LF1LD_0RC0RD_0RD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_774_06 : ~halts (TM_from_str "1RB0RG_1LC0RE_1RD0LD_1RA0LC_1RF1RD_0LE1RB_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LE_1LD0RD_1LA0RC_1LF1LD_0RE1LB_1RE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_774_07 : ~halts (TM_from_str "1RB0RG_1LC0RE_1RD0LD_1RA0LC_1RF1RD_1RA1RB_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LE_1LD0RD_1LA0RC_1LF1LD_1LA1LB_1RE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_774_08 : ~halts (TM_from_str "1RB0RG_1LC0RE_1RF0LD_1RA0LC_1RF0LE_1RA1RB_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LE_1LF0RD_1LA0RC_1LF0RE_1LA1LB_0LC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_774_09 : ~halts (TM_from_str "1RB0RG_1LC0RE_1RF0LD_1RA0LC_1RF1RD_0LE1RB_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LE_1LF0RD_1LA0RC_1LF1LD_0RE1LB_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_774_10 : ~halts (TM_from_str "1RB0RG_1LC0RE_1RF0LD_1RA0LC_1RF1RD_1RA0LA_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LE_1LF0RD_1LA0RC_1LF1LD_1LA0RA_0RD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_774_11 : ~halts (TM_from_str "1RB0RG_1LC0RE_1RF0LD_1RA0LC_1RF1RD_1RA1RB_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LE_1LF0RD_1LA0RC_1LF1LD_1LA1LB_1RE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_774_12 : ~halts (TM_from_str "1RB0RG_1LC0RE_1RF0RD_1RC0LE_1LD0LE_1LD0RA_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LE_1LF0LD_1LC0RE_1RD0RE_1RD0LA_1LF---") (CPS_LRU_FAR 20000 10000 2 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_774_13 : ~halts (TM_from_str "1RB0RG_1LC0RE_1RF1LD_0LE0LC_1LC0RG_---1RA_1LD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LE_1LF1RD_0RE0RC_1RC0LG_---1LA_1RD0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_774_14 : ~halts (TM_from_str "1RB0RG_1LC0RE_1RF1LD_0LE0LC_1LC0RG_---1RA_1LD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LE_1LF1RD_0RE0RC_1RC0LG_---1LA_1RD0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_774_15 : ~halts (TM_from_str "1RB0RG_1LC0RF_---0LD_1RE0LE_1RF0LB_0LA0LG_1LF0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LF_---0RD_1LE0RE_1LF0RB_0RA0RG_1RF0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_774_16 : ~halts (TM_from_str "1RB0RG_1LC0RF_0LA0LD_1LE0LE_0RB0LB_1RA---_1LB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LF_0RA0RD_1RE0RE_0LB0RB_1LA---_1RB1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_774_17 : ~halts (TM_from_str "1RB0RG_1LC0RF_0LA1RD_0RF1LE_---1LA_1LC1RD_0LD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LF_0RA1LD_0LF1RE_---1RA_1RC1LD_0RD0RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_774_18 : ~halts (TM_from_str "1RB0RG_1LC0RF_0LD0LC_1RE1RG_1LF0RC_---1RA_1LD1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LF_0RD0RC_1LE1LG_1RF0LC_---1LA_1RD1RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_774_19 : ~halts (TM_from_str "1RB0RG_1LC0RF_0LD1LD_1LE0LB_0LF0LC_0RA1RB_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LF_0RD1RD_1RE0RB_0RF0RC_0LA1LB_0LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_774_20 : ~halts (TM_from_str "1RB0RG_1LC0RF_0LD1LD_1RE0LC_1RA1RB_0RC0RD_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LF_0RD1RD_1LE0RC_1LA1LB_0LC0LD_---0RB") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_774_21 : ~halts (TM_from_str "1RB0RG_1LC0RF_0RA0LD_0LE1RF_1LA---_1LG0RA_0LD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LF_0LA0RD_0RE1LF_1RA---_1RG0LA_0RD0RC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_774_22 : ~halts (TM_from_str "1RB0RG_1LC0RF_0RA0LD_1LE---_0LC0LB_0RC1RD_1LA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LF_0LA0RD_1RE---_0RC0RB_0LC1LD_1RA0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_774_23 : ~halts (TM_from_str "1RB0RG_1LC0RF_0RA0LD_1LE---_0LC0LB_0RC1RD_1LA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LF_0LA0RD_1RE---_0RC0RB_0LC1LD_1RA0LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_774_24 : ~halts (TM_from_str "1RB0RG_1LC0RF_0RA0LD_1LE---_0LC0LB_0RC1RD_1LE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LF_0LA0RD_1RE---_0RC0RB_0LC1LD_1RE0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
