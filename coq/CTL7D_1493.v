(* CTL7D_1493.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1493) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1493_00 : ~halts (TM_from_str "1RB1RC_1RC0RF_1LD1RB_1RE1LE_0LA0LD_1RG1RA_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0LF_1RD1LB_1LE1RE_0RA0RD_1LG1LA_---0LE") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1493_01 : ~halts (TM_from_str "1RB1RC_1RC0RF_1LD1RF_1LE0LD_0LF0LG_1RA0LF_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0LF_1RD1LF_1RE0RD_0RF0RG_1LA0RF_---0LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1493_02 : ~halts (TM_from_str "1RB1RC_1RC0RF_1LD1RG_1RB0LE_0LC0LF_1RD1LE_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0LF_1RD1LG_1LB0RE_0RC0RF_1LD1RE_1LA---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1493_03 : ~halts (TM_from_str "1RB1RC_1RC0RG_1LD0RE_1RA1LE_1RA0RF_0LD0LF_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0LG_1RD0LE_1LA1RE_1LA0LF_0RD0RF_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1493_04 : ~halts (TM_from_str "1RB1RC_1RC0RG_1LD0RF_1RA0LE_0RC0LD_1RA1RA_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0LG_1RD0LF_1LA0RE_0LC0RD_1LA1LA_1RF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1493_05 : ~halts (TM_from_str "1RB1RC_1RC0RG_1LD0RF_1RA0LE_0RG0LD_1RA1RA_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0LG_1RD0LF_1LA0RE_0LG0RD_1LA1LA_1RD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1493_06 : ~halts (TM_from_str "1RB1RC_1RC0RG_1LD0RF_1RA0LE_0RG0LD_1RA1RA_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0LG_1RD0LF_1LA0RE_0LG0RD_1LA1LA_1RF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1493_07 : ~halts (TM_from_str "1RB1RC_1RC0RG_1LD0RF_1RA0LE_1RB0LD_1RA1RE_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0LG_1RD0LF_1LA0RE_1LB0RD_1LA1LE_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1493_08 : ~halts (TM_from_str "1RB1RC_1RC0RG_1LD0RF_1RA0LE_1RB0LD_1RA1RE_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0LG_1RD0LF_1LA0RE_1LB0RD_1LA1LE_0RE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1493_09 : ~halts (TM_from_str "1RB1RC_1RC0RG_1LD0RF_1RE0LE_1RB0LD_1RA1RE_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0LG_1RD0LF_1LE0RE_1LB0RD_1LA1LE_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1493_10 : ~halts (TM_from_str "1RB1RC_1RC0RG_1LD0RF_1RE0LE_1RB0LD_1RA1RE_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0LG_1RD0LF_1LE0RE_1LB0RD_1LA1LE_0RE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1493_11 : ~halts (TM_from_str "1RB1RC_1RC0RG_1LD1RA_1RE1LE_0LF0LD_1RA0LE_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0LG_1RD1LA_1LE1RE_0RF0RD_1LA0RE_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1493_12 : ~halts (TM_from_str "1RB1RC_1RC0RG_1LD1RF_0LE1LD_0RF0LG_1RC0RA_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0LG_1RD1LF_0RE1RD_0LF0RG_1LC0LA_---0RF") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1493_13 : ~halts (TM_from_str "1RB1RC_1RC0RG_1RD0LB_1LE0LE_1RF0LD_1RE0RA_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0LG_1LD0RB_1RE0RE_1LF0RD_1LE0LA_0LA---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1493_14 : ~halts (TM_from_str "1RB1RC_1RC0RG_1RD0LE_1LA0RB_0LF1LC_---0LG_1RB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0LG_1LD0RE_1RA0LB_0RF1RC_---0RG_1LB1RA") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1493_15 : ~halts (TM_from_str "1RB1RC_1RC0RG_1RD0RC_1RE0RA_1LF0LE_1RD0LE_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0LG_1LD0LC_1LE0LA_1RF0RE_1LD0RE_1LC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1493_16 : ~halts (TM_from_str "1RB1RC_1RC1LB_1RD0LF_1RE0LE_1RF0LD_1LE0RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC1RB_1LD0RF_1LE0RE_1LF0RD_1RE0LG_1LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1493_17 : ~halts (TM_from_str "1RB1RC_1RC1LB_1RD1LE_1LB1RF_---0LF_1RG0LC_0RA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC1RB_1LD1RE_1RB1LF_---0RF_1LG0RC_0LA0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1493_18 : ~halts (TM_from_str "1RB1RC_1RC1LC_1LD0RA_0RE0LD_0LC1RF_1RE0RG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC1RC_1RD0LA_0LE0RD_0RC1LF_1LE0LG_0LE---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1493_19 : ~halts (TM_from_str "1RB1RC_1RC1LD_1LB0RF_1LG0LE_1LC0LB_1LA1RF_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC1RD_1RB0LF_1RG0RE_1RC0RB_1RA1LF_---0RB") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1493_20 : ~halts (TM_from_str "1RB1RC_1RC1LD_1LB1RF_0LE1LD_0RF0LG_1RC0RA_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC1RD_1RB1LF_0RE1RD_0LF0RG_1LC0LA_---0RF") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1493_21 : ~halts (TM_from_str "1RB1RC_1RC1LD_1LD0RA_1LB1LE_1LF1RF_---0LG_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC1RD_1RD0LA_1RB1RE_1RF1LF_---0RG_1LA0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1493_22 : ~halts (TM_from_str "1RB1RC_1RC1LD_1LD1RF_0LE1LD_0RF0LG_1RC0RA_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC1RD_1RD1LF_0RE1RD_0LF0RG_1LC0LA_---0RF") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1493_23 : ~halts (TM_from_str "1RB1RC_1RC1LE_1LD0LC_1RF1LB_0RA1RG_1RE1RF_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC1RE_1RD0RC_1LF1RB_0LA1LG_1LE1LF_---0LF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1493_24 : ~halts (TM_from_str "1RB1RC_1RC1LE_1LD0RG_---1RB_1LF0LE_1LB1RD_0RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC1RE_1RD0LG_---1LB_1RF0RE_1RB1LD_0LA0LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
