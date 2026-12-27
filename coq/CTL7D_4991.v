(* CTL7D_4991.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4991) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4991_00 : ~halts (TM_from_str "1RB1LG_0RC---_1RD0LA_1LE0RF_0LA0LD_0RA0LB_1LD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC---_1LD0RA_1RE0LF_0RA0RD_0LA0RB_1RD0RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4991_01 : ~halts (TM_from_str "1RB1LG_0RC0LA_0RD0LA_0RE1RF_1LF---_1LA1RC_1LB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0RA_0LD0RA_0LE1LF_1RF---_1RA1LC_1RB0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4991_02 : ~halts (TM_from_str "1RB1LG_0RC0LB_0RD0RF_1RE0RG_1LF1LB_0LA0LE_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0RB_0LD0LF_1LE0LG_1RF1RB_0RA0RE_1LB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4991_03 : ~halts (TM_from_str "1RB1LG_0RC1RD_0LD---_1LE0RF_1LA0LB_0RA1LC_0LF1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1LD_0RD---_1RE0LF_1RA0RB_0LA1RC_0RF1RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4991_04 : ~halts (TM_from_str "1RB1LG_1LC---_1LF1RD_1RA1RE_0RF1RD_1RC0LG_0RB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC---_1RF1LD_1LA1LE_0LF1LD_1LC0RG_0LB0RF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4991_05 : ~halts (TM_from_str "1RB1LG_1LC0RA_1LD0LC_1RE0LA_0RA1RF_1RE---_1RB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LA_1RD0RC_1LE0RA_0LA1LF_1LE---_1LB0LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4991_06 : ~halts (TM_from_str "1RB1LG_1LC0RA_1LD0LC_1RE0LA_0RA1RF_1RE---_1RB1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LA_1RD0RC_1LE0RA_0LA1LF_1LE---_1LB1LB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4991_07 : ~halts (TM_from_str "1RB1LG_1LC0RA_1LD0LC_1RE0LA_0RA1RF_1RE---_1RG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LA_1RD0RC_1LE0RA_0LA1LF_1LE---_1LG0LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4991_08 : ~halts (TM_from_str "1RB1LG_1LC0RA_1LD0LC_1RE0LA_1LB1RF_1RE---_1RB1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LA_1RD0RC_1LE0RA_1RB1LF_1LE---_1LB1LB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4991_09 : ~halts (TM_from_str "1RB1LG_1LC0RA_1LD0LC_1RE0LA_1LG1RF_0RE---_1RB1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LA_1RD0RC_1LE0RA_1RG1LF_0LE---_1LB1LB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4991_10 : ~halts (TM_from_str "1RB1LG_1LC0RA_1LD0LC_1RE0LG_0RA1RF_1RE---_1RB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LA_1RD0RC_1LE0RG_0LA1LF_1LE---_1LB0LE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4991_11 : ~halts (TM_from_str "1RB1LG_1LC0RA_1LD0LC_1RE0LG_0RA1RF_1RE---_1RB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LA_1RD0RC_1LE0RG_0LA1LF_1LE---_1LB0LG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4991_12 : ~halts (TM_from_str "1RB1LG_1LC0RA_1LD0LC_1RE0LG_1LA1RF_1RE---_1RB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LA_1RD0RC_1LE0RG_1RA1LF_1LE---_1LB0LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4991_13 : ~halts (TM_from_str "1RB1LG_1LC0RA_1LD0LC_1RE0LG_1LA1RF_1RE---_1RB1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LA_1RD0RC_1LE0RG_1RA1LF_1LE---_1LB1RB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4991_14 : ~halts (TM_from_str "1RB1LG_1LC0RA_1LD0LC_1RE0LG_1LB1RF_1RE---_1RB1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LA_1RD0RC_1LE0RG_1RB1LF_1LE---_1LB1RB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4991_15 : ~halts (TM_from_str "1RB1LG_1LC0RA_1LD0LC_1RE0LG_1LG1RF_1RE---_1RB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LA_1RD0RC_1LE0RG_1RG1LF_1LE---_1LB0LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4991_16 : ~halts (TM_from_str "1RB1LG_1LC0RA_1LD0LC_1RE0LG_1LG1RF_1RE---_1RB1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LA_1RD0RC_1LE0RG_1RG1LF_1LE---_1LB1RB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4991_17 : ~halts (TM_from_str "1RB1LG_1LC0RC_1RE1LD_1RE0LA_---0RF_1RA0LF_0LA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LC_1LE1RD_1LE0RA_---0LF_1LA0RF_0RA1LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4991_18 : ~halts (TM_from_str "1RB1LG_1LC0RC_1RE1LD_1RE0LA_---0RF_1RA0LF_1RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LC_1LE1RD_1LE0RA_---0LF_1LA0RF_1LA0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4991_19 : ~halts (TM_from_str "1RB1LG_1LC0RC_1RE1LD_1RE0LA_---0RF_1RA0LF_1RC1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LC_1LE1RD_1LE0RA_---0LF_1LA0RF_1LC1LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4991_20 : ~halts (TM_from_str "1RB1LG_1LC0RC_1RE1LD_1RE0LA_---0RF_1RC0LG_1RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LC_1LE1RD_1LE0RA_---0LF_1LC0RG_1LA0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4991_21 : ~halts (TM_from_str "1RB1LG_1LC0RC_1RE1LD_1RE0LA_---0RF_1RC0LG_1RA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LC_1LE1RD_1LE0RA_---0LF_1LC0RG_1LA1LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4991_22 : ~halts (TM_from_str "1RB1LG_1LC0RC_1RE1LD_1RE0RA_---0RF_1RA0LF_0LA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LC_1LE1RD_1LE0LA_---0LF_1LA0RF_0RA1LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4991_23 : ~halts (TM_from_str "1RB1LG_1LC0RC_1RE1LD_1RE1RA_---0RF_1RA0LF_0LA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LC_1LE1RD_1LE1LA_---0LF_1LA0RF_0RA0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4991_24 : ~halts (TM_from_str "1RB1LG_1LC0RC_1RE1LD_1RE1RA_---0RF_1RA0LG_1RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LC_1LE1RD_1LE1LA_---0LF_1LA0RG_1LA0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
