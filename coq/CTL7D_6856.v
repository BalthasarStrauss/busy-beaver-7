(* CTL7D_6856.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6856) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6856_00 : ~halts (TM_from_str "1RB1RD_1RC0LG_1LC1LA_0RB0RE_---0RF_0RC1LD_0LF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RG_1RC1RA_0LB0LE_---0LF_0LC1RD_0RF1LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6856_01 : ~halts (TM_from_str "1RB1RD_1RC0LG_1LC1LA_0RG0RE_---0RF_0LD0LC_0RC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RG_1RC1RA_0LG0LE_---0LF_0RD0RC_0LC1LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6856_02 : ~halts (TM_from_str "1RB1RD_1RC0RG_1LC1LA_0LF0RE_---0RF_0RC0LD_0LA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0LG_1RC1RA_0RF0LE_---0LF_0LC0RD_0RA1RF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6856_03 : ~halts (TM_from_str "1RB1RD_1RC0RG_1LC1LA_0RC0RE_---0RF_0RC0LC_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0LG_1RC1RA_0LC0LE_---0LF_0LC0RC_0RA1RG") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6856_04 : ~halts (TM_from_str "1RB1RD_1RC1LD_1LB1RF_0RG0LE_1LF1LE_1RC0RA_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1RD_1RB1LF_0LG0RE_1RF1RE_1LC0LA_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6856_05 : ~halts (TM_from_str "1RB1RD_1RC1LD_1LB1RF_1RG0LE_1LF1LE_1RC0RA_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1RD_1RB1LF_1LG0RE_1RF1RE_1LC0LA_---1LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6856_06 : ~halts (TM_from_str "1RB1RD_1RC1LF_1RD0RE_1LE0LG_0LF0LA_0LB1LG_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1RF_1LD0LE_1RE0RG_0RF0RA_0RB1RG_---0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6856_07 : ~halts (TM_from_str "1RB1RE_0LC1LE_1LB1RD_1RC0RA_0RG0LF_1LD1LF_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC1RE_1RB1LD_1LC0LA_0LG0RF_1RD1RF_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6856_08 : ~halts (TM_from_str "1RB1RE_0RC0RB_1LD1RB_0LA0LE_1LD0LF_0LG---_0LD1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0LB_1RD1LB_0RA0RE_1RD0RF_0RG---_0RD1RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6856_09 : ~halts (TM_from_str "1RB1RE_0RC0RG_0RD0LF_1LD1LE_0RC0LF_1RA0LE_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0LG_0LD0RF_1RD1RE_0LC0RF_1LA0RE_---1LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6856_10 : ~halts (TM_from_str "1RB1RE_0RC1RD_1LA1RC_0RE1LG_1LF0RD_0LF0LA_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC1LD_1RA1LC_0LE1RG_1RF0LD_0RF0RA_0RE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6856_11 : ~halts (TM_from_str "1RB1RE_1LC0LC_1RD1LC_---1RA_1RF0LB_0RG0RF_1LB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RC_1LD1RC_---1LA_1LF0RB_0LG0LF_1RB1LG") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6856_12 : ~halts (TM_from_str "1RB1RE_1LC0LF_1RF0LD_1RE0LC_0RD---_0RB1RG_1RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RF_1LF0RD_1LE0RC_0LD---_0LB1LG_1LA1LG") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6856_13 : ~halts (TM_from_str "1RB1RE_1LC0LG_0RA1LD_0LB0RB_1RF0LD_0RD1LA_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RG_0LA1RD_0RB0LB_1LF0RD_0LD1RA_1RD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6856_14 : ~halts (TM_from_str "1RB1RE_1LC0RF_1RE0LD_1LC0LC_1RA0LE_1RA1RG_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LF_1LE0RD_1RC0RC_1LA0RE_1LA1LG_1RD---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6856_15 : ~halts (TM_from_str "1RB1RE_1LC1LB_1RD0LB_0LD1RE_0RA1RF_0RG1RD_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RB_1LD0RB_0RD1LE_0LA1LF_0LG1LD_---1RB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6856_16 : ~halts (TM_from_str "1RB1RE_1LC1RA_1LF1LD_0RB0LF_1RB0RB_1RG0LE_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LA_1RF1RD_0LB0RF_1LB0LB_1LG0RE_---0LC") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6856_17 : ~halts (TM_from_str "1RB1RE_1LC1RB_1RD0LB_0RE1LD_1RF0RA_---1RG_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LB_1LD0RB_0LE1RD_1LF0LA_---1LG_1LA0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6856_18 : ~halts (TM_from_str "1RB1RE_1LC1RF_1RE0LD_1LC1LD_0RA1RB_0RG1RE_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LF_1LE0RD_1RC1RD_0LA1LB_0LG1LE_---1LE") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6856_19 : ~halts (TM_from_str "1RB1RE_1RC0LB_0RD0RA_1LD1LB_1RF1RB_0LB0RG_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0RB_0LD0LA_1RD1RB_1LF1LB_0RB0LG_---0LC") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6856_20 : ~halts (TM_from_str "1RB1RE_1RC0LB_0RD0RA_1LD1LB_1RF1RB_1LE0RG_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0RB_0LD0LA_1RD1RB_1LF1LB_1RE0LG_---0LC") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6856_21 : ~halts (TM_from_str "1RB1RE_1RC0LB_0RD0RA_1LD1LB_1RF1RB_1RD0RG_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0RB_0LD0LA_1RD1RB_1LF1LB_1LD0LG_---0LC") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6856_22 : ~halts (TM_from_str "1RB1RE_1RC0LB_1RD1LA_0RE1RF_1LB1LC_---0RG_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0RB_1LD1RA_0LE1LF_1RB1RC_---0LG_0LA1LG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6856_23 : ~halts (TM_from_str "1RB1RE_1RC0RA_1RD0RG_1RE0LF_1LF0LD_0RE1LA_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0LA_1LD0LG_1LE0RF_1RF0RD_0LE1RA_1LD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6856_24 : ~halts (TM_from_str "1RB1RE_1RC0RB_0LD0RA_0LF0RE_1LF---_1RG0LC_1RF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0LB_0RD0LA_0RF0LE_1RF---_1LG0RC_1LF0RA") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
