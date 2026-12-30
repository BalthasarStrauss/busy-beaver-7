(* CTL7D_087.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 87) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_087_00 : ~halts (TM_from_str "1RB1RC_1LA1RF_0LG0RD_1LE0RB_1LF1RE_1RA0LF_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_0RG0LD_1RE0LB_1RF1LE_1LA0RF_---1LD") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_087_01 : ~halts (TM_from_str "1RB1RC_1LA1RF_0LG0RD_1LE0RB_1LF1RF_1RA0LF_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_0RG0LD_1RE0LB_1RF1LF_1LA0RF_---0RE") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_087_02 : ~halts (TM_from_str "1RB1RC_1LA1RF_0LG0RD_1LE0RB_1LF1RF_1RA0LF_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_0RG0LD_1RE0LB_1RF1LF_1LA0RF_---1RE") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_087_03 : ~halts (TM_from_str "1RB1RC_1LA1RF_0LG0RD_1LE0RB_1LF1RF_1RA0LF_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_0RG0LD_1RE0LB_1RF1LF_1LA0RF_---1LD") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_087_04 : ~halts (TM_from_str "1RB1RC_1LA1RF_0LG0RD_1LE0RB_1LF1RG_1RA0LF_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_0RG0LD_1RE0LB_1RF1LG_1LA0RF_---1RE") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_087_05 : ~halts (TM_from_str "1RB1RC_1LA1RF_0LG0RD_1LE0RB_1LF1RG_1RA0LF_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_0RG0LD_1RE0LB_1RF1LG_1LA0RF_---1LD") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_087_06 : ~halts (TM_from_str "1RB1RC_1LA1RF_0RE0RD_1LE0RB_1LF0LG_1RA0LF_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_0LE0LD_1RE0LB_1RF0RG_1LA0RF_0RA---") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_087_07 : ~halts (TM_from_str "1RB1RC_1LA1RF_0RE0RD_1LE0RB_1LF0LG_1RA0LF_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_0LE0LD_1RE0LB_1RF0RG_1LA0RF_0RB---") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_087_08 : ~halts (TM_from_str "1RB1RC_1LA1RF_0RE0RD_1LE0RB_1LF0LG_1RA0LF_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_0LE0LD_1RE0LB_1RF0RG_1LA0RF_0RC---") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_087_09 : ~halts (TM_from_str "1RB1RC_1LA1RF_0RE0RD_1LE0RB_1LF0LG_1RA0LF_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_0LE0LD_1RE0LB_1RF0RG_1LA0RF_0RD---") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_087_10 : ~halts (TM_from_str "1RB1RC_1LA1RF_0RE0RD_1LE0RB_1LF0LG_1RA0LF_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_0LE0LD_1RE0LB_1RF0RG_1LA0RF_0RF---") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_087_11 : ~halts (TM_from_str "1RB1RC_1LA1RF_0RE0RD_1LE0RB_1LF0LG_1RA0LF_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_0LE0LD_1RE0LB_1RF0RG_1LA0RF_0LA---") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_087_12 : ~halts (TM_from_str "1RB1RC_1LA1RF_0RE0RD_1LE0RB_1LF0LG_1RA0LF_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_0LE0LD_1RE0LB_1RF0RG_1LA0RF_0LB---") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_087_13 : ~halts (TM_from_str "1RB1RC_1LA1RF_0RE0RD_1LE0RB_1LF0LG_1RA0LF_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_0LE0LD_1RE0LB_1RF0RG_1LA0RF_0LC---") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_087_14 : ~halts (TM_from_str "1RB1RC_1LA1RF_0RE0RD_1LE0RB_1LF0LG_1RA0LF_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_0LE0LD_1RE0LB_1RF0RG_1LA0RF_0LD---") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_087_15 : ~halts (TM_from_str "1RB1RC_1LA1RF_0RE0RD_1LE0RB_1LF0LG_1RA0LF_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_0LE0LD_1RE0LB_1RF0RG_1LA0RF_0LE---") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_087_16 : ~halts (TM_from_str "1RB1RC_1LA1RF_0RE0RD_1LE0RB_1LF0LG_1RA0LF_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_0LE0LD_1RE0LB_1RF0RG_1LA0RF_0LF---") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_087_17 : ~halts (TM_from_str "1RB1RC_1LA1RF_0RE0RD_1LE0RB_1LF0LG_1RA0LF_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_0LE0LD_1RE0LB_1RF0RG_1LA0RF_1RA---") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_087_18 : ~halts (TM_from_str "1RB1RC_1LA1RF_0RE0RD_1LE0RB_1LF0LG_1RA0LF_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_0LE0LD_1RE0LB_1RF0RG_1LA0RF_1RB---") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_087_19 : ~halts (TM_from_str "1RB1RC_1LA1RF_0RE0RD_1LE0RB_1LF0LG_1RA0LF_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_0LE0LD_1RE0LB_1RF0RG_1LA0RF_1RC---") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_087_20 : ~halts (TM_from_str "1RB1RC_1LA1RF_0RE0RD_1LE0RB_1LF0LG_1RA0LF_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_0LE0LD_1RE0LB_1RF0RG_1LA0RF_1RD---") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_087_21 : ~halts (TM_from_str "1RB1RC_1LA1RF_0RE0RD_1LE0RB_1LF0LG_1RA0LF_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_0LE0LD_1RE0LB_1RF0RG_1LA0RF_1RF---") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_087_22 : ~halts (TM_from_str "1RB1RC_1LA1RF_0RE0RD_1LE0RB_1LF0LG_1RA0LF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_0LE0LD_1RE0LB_1RF0RG_1LA0RF_1LA---") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_087_23 : ~halts (TM_from_str "1RB1RC_1LA1RF_0RE0RD_1LE0RB_1LF0LG_1RA0LF_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_0LE0LD_1RE0LB_1RF0RG_1LA0RF_1LB---") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_087_24 : ~halts (TM_from_str "1RB1RC_1LA1RF_0RE0RD_1LE0RB_1LF0LG_1RA0LF_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_0LE0LD_1RE0LB_1RF0RG_1LA0RF_1LC---") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
