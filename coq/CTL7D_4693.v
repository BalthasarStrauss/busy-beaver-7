(* CTL7D_4693.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4693) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4693_00 : ~halts (TM_from_str "1RB0RF_1LC1LF_0RD0LB_1LB0RE_1RA0RG_0LC1RA_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RF_0LD0RB_1RB0LE_1LA0LG_0RC1LA_---1LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4693_01 : ~halts (TM_from_str "1RB0RF_1LC1RF_0LD0LC_0RE0LE_0RF0RB_1RA1RG_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LF_0RD0RC_0LE0RE_0LF0LB_1LA1LG_1LF---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4693_02 : ~halts (TM_from_str "1RB0RG_0RC---_1RD0RF_0RE1LF_1RF1RE_1LD0LA_1RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC---_1LD0LF_0LE1RF_1LF1LE_1RD0RA_1LA0RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4693_03 : ~halts (TM_from_str "1RB0RG_1LC0RC_1RG1RD_1LE1RD_1RF1LF_1LB0LE_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LC_1LG1LD_1RE1LD_1LF1RF_1RB0RE_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4693_04 : ~halts (TM_from_str "1RB0RG_1LC1RE_1RE1LD_1RB0LC_1RF1RB_0RA0LD_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LE_1LE1RD_1LB0RC_1LF1LB_0LA0RD_1LC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4693_05 : ~halts (TM_from_str "1RB1LA_1RC0RA_1RD0RG_1LE1RC_1LF0LE_1LA0LF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LA_1LD0LG_1RE1LC_1RF0RE_1RA0RF_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4693_06 : ~halts (TM_from_str "1RB1LD_1LC0RD_---1LA_1RF0LE_1LA1LE_1RG1LF_0LD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LD_---1RA_1LF0RE_1RA1RE_1LG1RF_0RD0LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4693_07 : ~halts (TM_from_str "1RB1LD_1LC1RE_1LA1RC_0LC0LA_0RB1RF_1RG1RB_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LE_1RA1LC_0RC0RA_0LB1LF_1LG1LB_1RE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4693_08 : ~halts (TM_from_str "1RB1LD_1RC0LF_1LD0RF_1LE0LA_0RF1LG_1LA1RF_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RF_1RD0LF_1RE0RA_0LF1RG_1RA1LF_---1RB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4693_09 : ~halts (TM_from_str "1RB1LD_1RC0RD_1LB---_1RF0LE_1LA1LE_1RG1LF_0LD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LD_1RB---_1LF0RE_1RA1RE_1LG1RF_0RD0LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4693_10 : ~halts (TM_from_str "1RB1LE_0RC---_1LD0LD_1RE0LC_1RF0RD_1LG0RG_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC---_1RD0RD_1LE0RC_1LF0LD_1RG0LG_1LA0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4693_11 : ~halts (TM_from_str "1RB1LE_0RC---_1RD1LC_1LA0RF_1RF0LG_1RG1RF_1LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC---_1LD1RC_1RA0LF_1LF0RG_1LG1LF_1RA0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4693_12 : ~halts (TM_from_str "1RB1LE_0RC1LB_1RD1RF_0LA1RG_0LB1LE_1RC0RA_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1RB_1LD1LF_0RA1LG_0RB1RE_1LC0LA_---0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4693_13 : ~halts (TM_from_str "1RB1LE_1LC1RF_1RE1RD_0LE0RC_1LA0LA_1RG1RB_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LF_1LE1LD_0RE0LC_1RA0RA_1LG1LB_0RA---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4693_14 : ~halts (TM_from_str "1RB1LF_0RC0RG_1LD1LE_0RE0LA_1LA1RE_0LD1LD_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0LG_1RD1RE_0LE0RA_1RA1LE_0RD1RD_---0LA") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4693_15 : ~halts (TM_from_str "1RB1LG_1LC0RD_---1LD_1RB1RE_1RD0LF_1LA1LF_0RE1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LD_---1RD_1LB1LE_1LD0RF_1RA1RF_0LE1RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4693_16 : ~halts (TM_from_str "1RB1LG_1RC1LB_1LD0RB_1LE0LD_0LA1LF_1RD0RC_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1RB_1RD0LB_1RE0RD_0RA1RF_1LD0LC_0RC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4693_17 : ~halts (TM_from_str "1RB1RA_0LC1RG_1RA1RD_1LE0RD_1LF1LC_0LE1RD_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RC1LG_1LA1LD_1RE0LD_1RF1RC_0RE1LD_0LF---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4693_18 : ~halts (TM_from_str "1RB1RA_0RC0RG_1LD0RC_1LE0LA_0LD1LF_1RA1RC_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0LG_1RD0LC_1RE0RA_0RD1RF_1LA1LC_1RF---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4693_19 : ~halts (TM_from_str "1RB1RA_1LC1RA_0RG0LD_1LE1LF_1RE0RA_0RE0LC_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LA_0LG0RD_1RE1RF_1LE0LA_0LE0RC_0RB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4693_20 : ~halts (TM_from_str "1RB1RA_1LC1RD_0RD0LC_1RA1LE_0RF1LB_---1RG_1LA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LD_0LD0RC_1LA1RE_0LF1RB_---1LG_1RA0LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4693_21 : ~halts (TM_from_str "1RB1RA_1RC0RB_1RD0LE_1LE0RG_1LE1LF_1LE0LA_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LB_1LD0RE_1RE0LG_1RE1RF_1RE0RA_0RE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4693_22 : ~halts (TM_from_str "1RB1RA_1RC0RB_1RD0LE_1LE1RG_0RE1LF_1LE0LA_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LB_1LD0RE_1RE1LG_0LE1RF_1RE0RA_0RC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4693_23 : ~halts (TM_from_str "1RB1RA_1RC0RB_1RD0LE_1LE1RG_1LD1LF_1LE0LA_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LB_1LD0RE_1RE1LG_1RD1RF_1RE0RA_1RF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4693_24 : ~halts (TM_from_str "1RB1RB_0RC0LD_0RD0RB_1LE1RF_1LD1LF_1RG0LA_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_0LC0RD_0LD0LB_1RE1LF_1RD1RF_1LG0RA_---1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
