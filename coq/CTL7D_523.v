(* CTL7D_523.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 523) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_523_00 : ~halts (TM_from_str "1RB0RB_0RC---_0LD0LG_1LE1RG_1RF0LC_1RA1RG_1RE1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC---_0RD0RG_1RE1LG_1LF0RC_1LA1LG_1LE1RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_523_01 : ~halts (TM_from_str "1RB0RB_0RC---_1LD0LG_1RE0LA_0RF1RD_1RG1LC_1LC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC---_1RD0RG_1LE0RA_0LF1LD_1LG1RC_1RC1LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_523_02 : ~halts (TM_from_str "1RB0RB_0RC---_1LD1RE_0RE0LC_0RG0LF_1LE1LC_1RA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC---_1RD1LE_0LE0RC_0LG0RF_1RE1RC_1LA1RB") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_523_03 : ~halts (TM_from_str "1RB0RB_0RC0LB_1LD1RE_1LE1LC_0RF0LD_---1RG_1RF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC0RB_1RD1LE_1RE1RC_0LF0RD_---1LG_1LF0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_523_04 : ~halts (TM_from_str "1RB0RB_0RC0LB_1LD1RF_0LE---_1LB0RC_1LG1RD_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC0RB_1RD1LF_0RE---_1RB0LC_1RG1LD_0LA1LG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_523_05 : ~halts (TM_from_str "1RB0RB_0RC0LB_1LD1RF_0LE---_1LB0RC_1RG1RD_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC0RB_1RD1LF_0RE---_1RB0LC_1LG1LD_0LA1LG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_523_06 : ~halts (TM_from_str "1RB0RB_0RC0LB_1RD0LD_1RE1LG_1LF1LA_0LC1LF_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC0RB_1LD0RD_1LE1RG_1RF1RA_0RC1RF_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_523_07 : ~halts (TM_from_str "1RB0RB_0RC0LB_1RD0LD_1RE1LG_1LF1LA_0LC1LF_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC0RB_1LD0RD_1LE1RG_1RF1RA_0RC1RF_---0LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_523_08 : ~halts (TM_from_str "1RB0RB_0RC0LC_1LD1LE_0LE---_1RG0LF_1LB1LF_0RG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC0RC_1RD1RE_0RE---_1LG0RF_1RB1RF_0LG0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_523_09 : ~halts (TM_from_str "1RB0RB_0RC0LE_0RD1RA_1LE1RG_0LF1LB_1LA0LB_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC0RE_0LD1LA_1RE1LG_0RF1RB_1RA0RB_1LF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_523_10 : ~halts (TM_from_str "1RB0RB_0RC0LE_1LD---_1LE1RG_0LF0LB_1RF0RD_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC0RE_1RD---_1RE1LG_0RF0RB_1LF0LD_0LA1LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_523_11 : ~halts (TM_from_str "1RB0RB_0RC0LE_1LD0RD_1LE1RF_1LF1RE_1RG0LC_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC0RE_1RD0LD_1RE1LF_1RF1LE_1LG0RC_---0LA") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_523_12 : ~halts (TM_from_str "1RB0RB_0RC0LE_1RD1RG_1LB---_0LF1RD_0RA1LA_1RF1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC0RE_1LD1LG_1RB---_0RF1LD_0LA1RA_1LF1LC") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_523_13 : ~halts (TM_from_str "1RB0RB_0RC0LG_1LD0RA_1LE---_1LF0LB_1LA0LC_0LE1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC0RG_1RD0LA_1RE---_1RF0RB_1RA0RC_0RE1LB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_523_14 : ~halts (TM_from_str "1RB0RB_0RC0RC_1LD0RF_1LE---_1RA0LF_0LG0LF_0RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC0LC_1RD0LF_1RE---_1LA0RF_0RG0RF_0LA0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_523_15 : ~halts (TM_from_str "1RB0RB_0RC0RE_0LD0RA_1LE0LF_1RC1LD_0LG---_1LE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC0LE_0RD0LA_1RE0RF_1LC1RD_0RG---_1RE0RG") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_523_16 : ~halts (TM_from_str "1RB0RB_0RC0RE_0LD0RA_1LE0LG_1RC1LF_1LE0LG_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC0LE_0RD0LA_1RE0RG_1LC1RF_1RE0RG_0RB---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_523_17 : ~halts (TM_from_str "1RB0RB_0RC0RE_1LD1RB_1LE0LA_0LF0LD_1LG---_0LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC0LE_1RD1LB_1RE0RA_0RF0RD_1RG---_0RA0RC") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_523_18 : ~halts (TM_from_str "1RB0RB_0RC0RF_1LD0LA_1LE0LG_1RA0LC_1RB0RD_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC0LF_1RD0RA_1RE0RG_1LA0RC_1LB0LD_1RC---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_523_19 : ~halts (TM_from_str "1RB0RB_0RC0RF_1LD1LE_1LE0LG_1RA0LF_1RE0LC_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC0LF_1RD1RE_1RE0RG_1LA0RF_1LE0RC_---1RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_523_20 : ~halts (TM_from_str "1RB0RB_0RC0RF_1RD0LD_1RE1LG_1LF1LA_0LC1LF_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC0LF_1LD0RD_1LE1RG_1RF1RA_0RC1RF_---0LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_523_21 : ~halts (TM_from_str "1RB0RB_0RC1LB_1LD0LG_0LE---_0RE0LF_1RA1LC_1RF0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC1RB_1RD0RG_0RE---_0LE0RF_1LA1RC_1LF0RE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_523_22 : ~halts (TM_from_str "1RB0RB_0RC1LF_1RD0LG_1RE0RD_0LB0LC_1LE1LA_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC1RF_1LD0RG_1LE0LD_0RB0RC_1RE1RA_0RB---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_523_23 : ~halts (TM_from_str "1RB0RB_0RC1LF_1RD0RC_1LD0LE_0LB1RF_1RA0LG_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC1RF_1LD0LC_1RD0RE_0RB1LF_1LA0RG_---1RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_523_24 : ~halts (TM_from_str "1RB0RB_0RC1LF_1RD0RD_1RE0RG_0LB0LE_1LE1LA_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC1RF_1LD0LD_1LE0LG_0RB0RE_1RE1RA_---1RB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
