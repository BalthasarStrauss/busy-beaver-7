(* CTL7D_101.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 101) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_101_00 : ~halts (TM_from_str "1RB1RC_1LA1RF_1LG0RD_1LE0RB_1LF---_1RA0LF_1LF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_1RG0LD_1RE0LB_1RF---_1LA0RF_1RF1RG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_101_01 : ~halts (TM_from_str "1RB1RC_1LA1RF_1LG0RD_1LE0RB_1LF---_1RA0LF_1LF1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_1RG0LD_1RE0LB_1RF---_1LA0RF_1RF1LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_101_02 : ~halts (TM_from_str "1RB1RC_1LA1RF_1LG0RD_1LE0RB_1LF---_1RA0LF_1LG0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_1RG0LD_1RE0LB_1RF---_1LA0RF_1RG0RG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_101_03 : ~halts (TM_from_str "1RB1RC_1LA1RF_1LG0RD_1LE0RB_1LF---_1RA0LF_1LG0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_1RG0LD_1RE0LB_1RF---_1LA0RF_1RG0LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_101_04 : ~halts (TM_from_str "1RB1RC_1LA1RF_1LG0RD_1LE0RB_1LF---_1RA0LF_1LG1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_1RG0LD_1RE0LB_1RF---_1LA0RF_1RG1RG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_101_05 : ~halts (TM_from_str "1RB1RC_1LA1RF_1LG0RD_1LE0RB_1LF---_1RA0LF_1LG1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_1RG0LD_1RE0LB_1RF---_1LA0RF_1RG1LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_101_06 : ~halts (TM_from_str "1RB1RC_1LA1RF_1LG0RD_1LE0RB_1LF---_1RA0LF_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_1RG0LD_1RE0LB_1RF---_1LA0RF_1LA0RG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_101_07 : ~halts (TM_from_str "1RB1RC_1LA1RF_1LG0RD_1LE0RB_1LF---_1RA0LF_1RA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_1RG0LD_1RE0LB_1RF---_1LA0RF_1LA0LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_101_08 : ~halts (TM_from_str "1RB1RC_1LA1RF_1LG0RD_1LE0RB_1LF---_1RA0LF_1RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_1RG0LD_1RE0LB_1RF---_1LA0RF_1LA1RG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_101_09 : ~halts (TM_from_str "1RB1RC_1LA1RF_1LG0RD_1LE0RB_1LF---_1RA0LF_1RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_1RG0LD_1RE0LB_1RF---_1LA0RF_1LA1LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_101_10 : ~halts (TM_from_str "1RB1RC_1LA1RF_1LG0RD_1LE0RB_1LF---_1RA0LF_1RB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_1RG0LD_1RE0LB_1RF---_1LA0RF_1LB0RG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_101_11 : ~halts (TM_from_str "1RB1RC_1LA1RF_1LG0RD_1LE0RB_1LF---_1RA0LF_1RB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_1RG0LD_1RE0LB_1RF---_1LA0RF_1LB0LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_101_12 : ~halts (TM_from_str "1RB1RC_1LA1RF_1LG0RD_1LE0RB_1LF---_1RA0LF_1RB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_1RG0LD_1RE0LB_1RF---_1LA0RF_1LB1RG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_101_13 : ~halts (TM_from_str "1RB1RC_1LA1RF_1LG0RD_1LE0RB_1LF---_1RA0LF_1RB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_1RG0LD_1RE0LB_1RF---_1LA0RF_1LB1LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_101_14 : ~halts (TM_from_str "1RB1RC_1LA1RF_1LG0RD_1LE0RB_1LF---_1RA0LF_1RC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_1RG0LD_1RE0LB_1RF---_1LA0RF_1LC0RG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_101_15 : ~halts (TM_from_str "1RB1RC_1LA1RF_1LG0RD_1LE0RB_1LF---_1RA0LF_1RC0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_1RG0LD_1RE0LB_1RF---_1LA0RF_1LC0LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_101_16 : ~halts (TM_from_str "1RB1RC_1LA1RF_1LG0RD_1LE0RB_1LF---_1RA0LF_1RC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_1RG0LD_1RE0LB_1RF---_1LA0RF_1LC1RG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_101_17 : ~halts (TM_from_str "1RB1RC_1LA1RF_1LG0RD_1LE0RB_1LF---_1RA0LF_1RC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_1RG0LD_1RE0LB_1RF---_1LA0RF_1LC1LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_101_18 : ~halts (TM_from_str "1RB1RC_1LA1RF_1LG0RD_1LE0RB_1LF---_1RA0LF_1RD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_1RG0LD_1RE0LB_1RF---_1LA0RF_1LD1RG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_101_19 : ~halts (TM_from_str "1RB1RC_1LA1RF_1LG0RD_1LE0RB_1LF---_1RA0LF_1RE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_1RG0LD_1RE0LB_1RF---_1LA0RF_1LE0RG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_101_20 : ~halts (TM_from_str "1RB1RC_1LA1RF_1LG0RD_1LE0RB_1LF---_1RA0LF_1RF0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_1RG0LD_1RE0LB_1RF---_1LA0RF_1LF0RG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_101_21 : ~halts (TM_from_str "1RB1RC_1LA1RF_1LG0RD_1LE0RB_1LF---_1RA0LF_1RF0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_1RG0LD_1RE0LB_1RF---_1LA0RF_1LF0LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_101_22 : ~halts (TM_from_str "1RB1RC_1LA1RF_1LG0RD_1LE0RB_1LF---_1RA0LF_1RF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_1RG0LD_1RE0LB_1RF---_1LA0RF_1LF1RG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_101_23 : ~halts (TM_from_str "1RB1RC_1LA1RF_1LG0RD_1LE0RB_1LF---_1RA0LF_1RF1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_1RG0LD_1RE0LB_1RF---_1LA0RF_1LF1LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_101_24 : ~halts (TM_from_str "1RB1RC_1LA1RF_1LG0RD_1LE0RB_1LF---_1RA0LF_1RG0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_1RG0LD_1RE0LB_1RF---_1LA0RF_1LG0RG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
