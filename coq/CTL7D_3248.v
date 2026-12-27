(* CTL7D_3248.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3248) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3248_00 : ~halts (TM_from_str "1RB1RD_1LC1LC_1RA1LD_1RE0LG_0LB1RF_---0RC_1RB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RC_1LA1RD_1LE0RG_0RB1LF_---0LC_1LB0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3248_01 : ~halts (TM_from_str "1RB1RD_1LC1RF_1LF1LD_0RE0LC_1RG0LB_1RB0RA_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LF_1RF1RD_0LE0RC_1LG0RB_1LB0LA_0LC---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3248_02 : ~halts (TM_from_str "1RB1RD_1LC1RF_1RD0LC_1LE0RB_1LC0LE_1RA1RG_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LF_1LD0RC_1RE0LB_1RC0RE_1LA1LG_1LF---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3248_03 : ~halts (TM_from_str "1RB1RD_1RC0LD_1LC0RA_1LE0RB_---0LF_1LG0LB_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RD_1RC0LA_1RE0LB_---0RF_1RG0RB_0RA1RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3248_04 : ~halts (TM_from_str "1RB1RD_1RC0RB_1LD1RA_1RE0LD_1RF---_1LG0RG_1RC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0LB_1RD1LA_1LE0RD_1LF---_1RG0LG_1LC0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3248_05 : ~halts (TM_from_str "1RB1RD_1RC0RE_1LC0RA_1RE1RG_1LF0RF_0LA0LF_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0LE_1RC0LA_1LE1LG_1RF0LF_0RA0RF_0RC---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3248_06 : ~halts (TM_from_str "1RB1RD_1RC1LE_1LA0LA_1RF0RC_1LD0LB_1LB0RG_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1RE_1RA0RA_1LF0LC_1RD0RB_1RB0LG_---1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3248_07 : ~halts (TM_from_str "1RB1RD_1RC1LG_1RD1RD_1LE1RB_---1LF_1LB0LC_0LE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1RG_1LD1LD_1RE1LB_---1RF_1RB0RC_0RE0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3248_08 : ~halts (TM_from_str "1RB1RD_1RC1RG_0RD0LF_1LE1RA_0RF0LE_1LC1LF_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1LG_0LD0RF_1RE1LA_0LF0RE_1RC1RF_---1RA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3248_09 : ~halts (TM_from_str "1RB1RE_0LB1RC_0RD1RG_1LE0RB_1LF1LE_---0LG_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RB1LC_0LD1LG_1RE0LB_1RF1RE_---0RG_1LA0RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3248_10 : ~halts (TM_from_str "1RB1RE_0LC0LB_1RC0RD_1LE1RD_1LA1LF_---1LG_1LB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC0RB_1LC0LD_1RE1LD_1RA1RF_---1RG_1RB0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3248_11 : ~halts (TM_from_str "1RB1RE_0LC0LB_1RD1LD_0RA1LA_0RF---_1LF0RG_0RB1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC0RB_1LD1RD_0LA1RA_0LF---_1RF0LG_0LB1LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3248_12 : ~halts (TM_from_str "1RB1RE_0LC0LD_0RC1LD_1LE1LB_0RF1RD_---1RG_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC0RD_0LC1RD_1RE1RB_0LF1LD_---1LG_0LA1LG") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3248_13 : ~halts (TM_from_str "1RB1RE_0RC0RE_1LD0LB_1RA1LG_1LF0RD_0LA1LC_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0LE_1RD0RB_1LA1RG_1RF0LD_0RA1RC_0RF---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3248_14 : ~halts (TM_from_str "1RB1RE_0RC0RG_1LD0LF_0LA1LD_0LC---_1RA1LC_0RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0LG_1RD0RF_0RA1RD_0RC---_1LA1RC_0LA0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3248_15 : ~halts (TM_from_str "1RB1RE_0RC1LG_0RD1RA_1LD0LA_0RF1RA_---0LD_0LB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC1RG_0LD1LA_1RD0RA_0LF1LA_---0RD_0RB1RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3248_16 : ~halts (TM_from_str "1RB1RE_1LB1RC_1RA1LD_1LC0LC_0RC1RF_1RG0RB_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RB1LC_1LA1RD_1RC0RC_0LC1LF_1LG0LB_---1RA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3248_17 : ~halts (TM_from_str "1RB1RE_1LC0LA_0LD0LC_1RD1LB_0RF1RG_1LD1RA_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RA_0RD0RC_1LD1RB_0LF1LG_1RD1LA_1RD---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3248_18 : ~halts (TM_from_str "1RB1RE_1LC0LA_0RA0LD_1LB1LF_0LG1RF_0RC---_1RC0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RA_0LA0RD_1RB1RF_0RG1LF_0LC---_1LC0LG") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3248_19 : ~halts (TM_from_str "1RB1RE_1LC0RA_0LD0LD_1LA1LG_1LF0LB_0LD0LE_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LA_0RD0RD_1RA1RG_1RF0RB_0RD0RE_0LE---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3248_20 : ~halts (TM_from_str "1RB1RE_1LC0RA_1LA0LD_1LE1LG_1LF0LB_0RD0LF_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LA_1RA0RD_1RE1RG_1RF0RB_0LD0RF_1RC---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3248_21 : ~halts (TM_from_str "1RB1RE_1LC0RD_0RA0LD_1LB0LD_0RG1RF_0RC---_0LB1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LD_0LA0RD_1RB0RD_0LG1LF_0LC---_0RB1RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3248_22 : ~halts (TM_from_str "1RB1RE_1LC0RE_1LF0LD_1LA0LG_0RF1LE_1LC1LA_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LE_1RF0RD_1RA0RG_0LF1RE_1RC1RA_---1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3248_23 : ~halts (TM_from_str "1RB1RE_1LC0RF_0LD1LD_1LE0LC_0LF1LB_1LG1RA_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LF_0RD1RD_1RE0RC_0RF1RB_1RG1LA_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3248_24 : ~halts (TM_from_str "1RB1RE_1LC0RF_1LG0LD_0LE---_1RF0RD_1LF0RG_0RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LF_1RG0RD_0RE---_1LF0LD_1RF0LG_0LA0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
