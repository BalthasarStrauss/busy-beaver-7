(* CTL7D_083.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 83) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_083_00 : ~halts (TM_from_str "1RB1RC_1LA1RF_0LG0RD_1LE0RB_1LF---_1RA0LF_1LG1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_0RG0LD_1RE0LB_1RF---_1LA0RF_1RG1RG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_083_01 : ~halts (TM_from_str "1RB1RC_1LA1RF_0LG0RD_1LE0RB_1LF---_1RA0LF_1LG1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_0RG0LD_1RE0LB_1RF---_1LA0RF_1RG1LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_083_02 : ~halts (TM_from_str "1RB1RC_1LA1RF_0LG0RD_1LE0RB_1LF---_1RA0LF_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_0RG0LD_1RE0LB_1RF---_1LA0RF_1LA0RG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_083_03 : ~halts (TM_from_str "1RB1RC_1LA1RF_0LG0RD_1LE0RB_1LF---_1RA0LF_1RA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_0RG0LD_1RE0LB_1RF---_1LA0RF_1LA0LC") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_083_04 : ~halts (TM_from_str "1RB1RC_1LA1RF_0LG0RD_1LE0RB_1LF---_1RA0LF_1RA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_0RG0LD_1RE0LB_1RF---_1LA0RF_1LA0LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_083_05 : ~halts (TM_from_str "1RB1RC_1LA1RF_0LG0RD_1LE0RB_1LF---_1RA0LF_1RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_0RG0LD_1RE0LB_1RF---_1LA0RF_1LA1RG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_083_06 : ~halts (TM_from_str "1RB1RC_1LA1RF_0LG0RD_1LE0RB_1LF---_1RA0LF_1RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_0RG0LD_1RE0LB_1RF---_1LA0RF_1LA1LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_083_07 : ~halts (TM_from_str "1RB1RC_1LA1RF_0LG0RD_1LE0RB_1LF---_1RA0LF_1RB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_0RG0LD_1RE0LB_1RF---_1LA0RF_1LB0RG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_083_08 : ~halts (TM_from_str "1RB1RC_1LA1RF_0LG0RD_1LE0RB_1LF---_1RA0LF_1RB0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_0RG0LD_1RE0LB_1RF---_1LA0RF_1LB0LC") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_083_09 : ~halts (TM_from_str "1RB1RC_1LA1RF_0LG0RD_1LE0RB_1LF---_1RA0LF_1RB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_0RG0LD_1RE0LB_1RF---_1LA0RF_1LB0LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_083_10 : ~halts (TM_from_str "1RB1RC_1LA1RF_0LG0RD_1LE0RB_1LF---_1RA0LF_1RB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_0RG0LD_1RE0LB_1RF---_1LA0RF_1LB1RG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_083_11 : ~halts (TM_from_str "1RB1RC_1LA1RF_0LG0RD_1LE0RB_1LF---_1RA0LF_1RB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_0RG0LD_1RE0LB_1RF---_1LA0RF_1LB1LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_083_12 : ~halts (TM_from_str "1RB1RC_1LA1RF_0LG0RD_1LE0RB_1LF---_1RA0LF_1RC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_0RG0LD_1RE0LB_1RF---_1LA0RF_1LC0RG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_083_13 : ~halts (TM_from_str "1RB1RC_1LA1RF_0LG0RD_1LE0RB_1LF---_1RA0LF_1RC0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_0RG0LD_1RE0LB_1RF---_1LA0RF_1LC0LC") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_083_14 : ~halts (TM_from_str "1RB1RC_1LA1RF_0LG0RD_1LE0RB_1LF---_1RA0LF_1RC0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_0RG0LD_1RE0LB_1RF---_1LA0RF_1LC0LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_083_15 : ~halts (TM_from_str "1RB1RC_1LA1RF_0LG0RD_1LE0RB_1LF---_1RA0LF_1RC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_0RG0LD_1RE0LB_1RF---_1LA0RF_1LC1RG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_083_16 : ~halts (TM_from_str "1RB1RC_1LA1RF_0LG0RD_1LE0RB_1LF---_1RA0LF_1RC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_0RG0LD_1RE0LB_1RF---_1LA0RF_1LC1LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_083_17 : ~halts (TM_from_str "1RB1RC_1LA1RF_0LG0RD_1LE0RB_1LF---_1RA0LF_1RD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_0RG0LD_1RE0LB_1RF---_1LA0RF_1LD1RG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_083_18 : ~halts (TM_from_str "1RB1RC_1LA1RF_0LG0RD_1LE0RB_1LF---_1RA0LF_1RE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_0RG0LD_1RE0LB_1RF---_1LA0RF_1LE0RG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_083_19 : ~halts (TM_from_str "1RB1RC_1LA1RF_0LG0RD_1LE0RB_1LF---_1RA0LF_1RE0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_0RG0LD_1RE0LB_1RF---_1LA0RF_1LE0LC") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_083_20 : ~halts (TM_from_str "1RB1RC_1LA1RF_0LG0RD_1LE0RB_1LF---_1RA0LF_1RF0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_0RG0LD_1RE0LB_1RF---_1LA0RF_1LF0RG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_083_21 : ~halts (TM_from_str "1RB1RC_1LA1RF_0LG0RD_1LE0RB_1LF---_1RA0LF_1RF0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_0RG0LD_1RE0LB_1RF---_1LA0RF_1LF0LC") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_083_22 : ~halts (TM_from_str "1RB1RC_1LA1RF_0LG0RD_1LE0RB_1LF---_1RA0LF_1RF0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_0RG0LD_1RE0LB_1RF---_1LA0RF_1LF0LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_083_23 : ~halts (TM_from_str "1RB1RC_1LA1RF_0LG0RD_1LE0RB_1LF---_1RA0LF_1RF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_0RG0LD_1RE0LB_1RF---_1LA0RF_1LF1RG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_083_24 : ~halts (TM_from_str "1RB1RC_1LA1RF_0LG0RD_1LE0RB_1LF---_1RA0LF_1RF1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_0RG0LD_1RE0LB_1RF---_1LA0RF_1LF1LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
