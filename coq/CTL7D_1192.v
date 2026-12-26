(* CTL7D_1192.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1192) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1192_00 : ~halts (TM_from_str "1RB1LF_1LB0RC_0RB1LD_0LE1LD_1LA0LD_1LG1LA_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RB0LC_0LB1RD_0RE1RD_1RA0RD_1RG1RA_0RD---") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1192_01 : ~halts (TM_from_str "1RB1LF_1LB1LC_1RD0LC_0RB1RE_0RC1LF_1LC0LG_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RB1RC_1LD0RC_0LB1LE_0LC1RF_1RC0RG_---1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1192_02 : ~halts (TM_from_str "1RB1LF_1LB1LC_1RD0RF_0LF1RE_---1RF_1RG0LA_0RC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RB1RC_1LD0LF_0RF1LE_---1LF_1LG0RA_0LC0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1192_03 : ~halts (TM_from_str "1RB1LF_1LB1RC_0RG0RD_0RE1LA_0LF---_1LA0LD_1RD0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RB1LC_0LG0LD_0LE1RA_0RF---_1RA0RD_1LD0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1192_04 : ~halts (TM_from_str "1RB1LF_1LB1RC_0RG0RD_1LE0RF_1RA1LD_0LE1LF_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RB1LC_0LG0LD_1RE0LF_1LA1RD_0RE1RF_---1LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1192_05 : ~halts (TM_from_str "1RB1LF_1LB1RC_1LA0RD_1RE1RB_0LB---_0LA0LG_1RE0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RB1LC_1RA0LD_1LE1LB_0RB---_0RA0RG_1LE0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1192_06 : ~halts (TM_from_str "1RB1LF_1LB1RC_1LA0RD_1RE1RB_1LA---_0LA0LG_1RE0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RB1LC_1RA0LD_1LE1LB_1RA---_0RA0RG_1LE0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1192_07 : ~halts (TM_from_str "1RB1LF_1LB1RC_1RC0RD_1RE1RB_1RF1LG_1LA1RG_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RB1LC_1LC0LD_1LE1LB_1LF1RG_1RA1LG_---0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1192_08 : ~halts (TM_from_str "1RB1LF_1LB1RC_1RE0RD_0RB1RB_1LF0RG_0LA1LE_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RB1LC_1LE0LD_0LB1LB_1RF0LG_0RA1RE_---1LA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1192_09 : ~halts (TM_from_str "1RB1LF_1LB1RC_1RF0RD_1RE1RB_1LA---_1LA1LG_0LF1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RB1LC_1LF0LD_1LE1LB_1RA---_1RA1RG_0RF1RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1192_10 : ~halts (TM_from_str "1RB1LF_1LB1RC_1RG0LD_0LE1LD_1RF1LF_0RG0LE_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RB1LC_1LG0RD_0RE1RD_1LF1RF_0LG0RE_---1LA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1192_11 : ~halts (TM_from_str "1RB1LF_1LB1RC_1RG0LD_0LE1LD_1RF1LF_0RG0RD_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RB1LC_1LG0RD_0RE1RD_1LF1RF_0LG0LD_---1LA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1192_12 : ~halts (TM_from_str "1RB1LF_1LB1RC_1RG0LD_1RE1LD_1RF1LF_0RG0LE_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RB1LC_1LG0RD_1LE1RD_1LF1RF_0LG0RE_---1LA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1192_13 : ~halts (TM_from_str "1RB1LF_1LC---_0RD0LD_1RE0LG_0RF0LF_1LB0RD_0LA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC---_0LD0RD_1LE0RG_0LF0RF_1RB0LD_0RA1RD") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1192_14 : ~halts (TM_from_str "1RB1LF_1LC---_0RD0LD_1RE0LG_0RF0LF_1LB0RD_0LA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC---_0LD0RD_1LE0RG_0LF0RF_1RB0LD_0RA1LE") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1192_15 : ~halts (TM_from_str "1RB1LF_1LC---_1LD0LC_1RD0RE_1LD1RF_0LA0RG_1RC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC---_1RD0RC_1LD0LE_1RD1LF_0RA0LG_1LC1LB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1192_16 : ~halts (TM_from_str "1RB1LF_1LC---_1LD1LC_1LE0LA_1RA0RF_1RG1LG_1RE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC---_1RD1RC_1RE0RA_1LA0LF_1LG1RG_1LE0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1192_17 : ~halts (TM_from_str "1RB1LF_1LC---_1LE0LD_1RE0LG_0RF0LF_1LB0RD_0LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC---_1RE0RD_1LE0RG_0LF0RF_1RB0LD_0RA0RC") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1192_18 : ~halts (TM_from_str "1RB1LF_1LC---_1RA0RD_0LF1RE_1LA0RG_0LA1LD_1LD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC---_1LA0LD_0RF1LE_1RA0LG_0RA1RD_1RD0LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1192_19 : ~halts (TM_from_str "1RB1LF_1LC---_1RG1LD_1RE0LD_0RF1LE_1RF0LC_1RG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC---_1LG1RD_1LE0RD_0LF1RE_1LF0RC_1LG1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1192_20 : ~halts (TM_from_str "1RB1LF_1LC0LA_---1LD_1LE1LB_0LF1RD_1RG0LE_0RF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0RA_---1RD_1RE1RB_0RF1LD_1LG0RE_0LF0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1192_21 : ~halts (TM_from_str "1RB1LF_1LC0LA_0LA1RD_1RE1LD_1LA0RD_1LG0LB_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0RA_0RA1LD_1LE1RD_1RA0LD_1RG0RB_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1192_22 : ~halts (TM_from_str "1RB1LF_1LC0LA_0LD1LB_1RE1RB_0RD0RE_1LF1LG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0RA_0RD1RB_1LE1LB_0LD0LE_1RF1RG_0RC---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1192_23 : ~halts (TM_from_str "1RB1LF_1LC0LA_0RD0LB_0RE1RD_0RF0RB_1LG1RC_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0RA_0LD0RB_0LE1LD_0LF0LB_1RG1LC_1RB---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1192_24 : ~halts (TM_from_str "1RB1LF_1LC0LA_0RE1RD_0RF1RC_1LF1RG_0LA0LB_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0RA_0LE1LD_0LF1LC_1RF1LG_0RA0RB_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
