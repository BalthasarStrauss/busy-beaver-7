(* CTL7D_092.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 92) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_092_00 : ~halts (TM_from_str "1RB1RC_1LA1RF_0RG0RD_1LE0RB_1LF---_1RA0LF_0RG0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_0LG0LD_1RE0LB_1RF---_1LA0RF_0LG0LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_092_01 : ~halts (TM_from_str "1RB1RC_1LA1RF_0RG0RD_1LE0RB_1LF---_1RA0LF_0RG1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_0LG0LD_1RE0LB_1RF---_1LA0RF_0LG1RG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_092_02 : ~halts (TM_from_str "1RB1RC_1LA1RF_0RG0RD_1LE0RB_1LF---_1RA0LF_0RG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_0LG0LD_1RE0LB_1RF---_1LA0RF_0LG1LA") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_092_03 : ~halts (TM_from_str "1RB1RC_1LA1RF_0RG0RD_1LE0RB_1LF---_1RA0LF_0RG1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_0LG0LD_1RE0LB_1RF---_1LA0RF_0LG1LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_092_04 : ~halts (TM_from_str "1RB1RC_1LA1RF_0RG0RD_1LE0RB_1LF---_1RA0LF_1LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_0LG0LD_1RE0LB_1RF---_1LA0RF_1RA0RC") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_092_05 : ~halts (TM_from_str "1RB1RC_1LA1RF_0RG0RD_1LE0RB_1LF---_1RA0LF_1LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_0LG0LD_1RE0LB_1RF---_1LA0RF_1RA0RG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_092_06 : ~halts (TM_from_str "1RB1RC_1LA1RF_0RG0RD_1LE0RB_1LF---_1RA0LF_1LA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_0LG0LD_1RE0LB_1RF---_1LA0RF_1RA0LA") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_092_07 : ~halts (TM_from_str "1RB1RC_1LA1RF_0RG0RD_1LE0RB_1LF---_1RA0LF_1LA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_0LG0LD_1RE0LB_1RF---_1LA0RF_1RA0LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_092_08 : ~halts (TM_from_str "1RB1RC_1LA1RF_0RG0RD_1LE0RB_1LF---_1RA0LF_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_0LG0LD_1RE0LB_1RF---_1LA0RF_1RA1RG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_092_09 : ~halts (TM_from_str "1RB1RC_1LA1RF_0RG0RD_1LE0RB_1LF---_1RA0LF_1LA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_0LG0LD_1RE0LB_1RF---_1LA0RF_1RA1LA") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_092_10 : ~halts (TM_from_str "1RB1RC_1LA1RF_0RG0RD_1LE0RB_1LF---_1RA0LF_1LA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_0LG0LD_1RE0LB_1RF---_1LA0RF_1RA1LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_092_11 : ~halts (TM_from_str "1RB1RC_1LA1RF_0RG0RD_1LE0RB_1LF---_1RA0LF_1LB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_0LG0LD_1RE0LB_1RF---_1LA0RF_1RB0RC") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_092_12 : ~halts (TM_from_str "1RB1RC_1LA1RF_0RG0RD_1LE0RB_1LF---_1RA0LF_1LB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_0LG0LD_1RE0LB_1RF---_1LA0RF_1RB0RG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_092_13 : ~halts (TM_from_str "1RB1RC_1LA1RF_0RG0RD_1LE0RB_1LF---_1RA0LF_1LB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_0LG0LD_1RE0LB_1RF---_1LA0RF_1RB0LA") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_092_14 : ~halts (TM_from_str "1RB1RC_1LA1RF_0RG0RD_1LE0RB_1LF---_1RA0LF_1LB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_0LG0LD_1RE0LB_1RF---_1LA0RF_1RB0LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_092_15 : ~halts (TM_from_str "1RB1RC_1LA1RF_0RG0RD_1LE0RB_1LF---_1RA0LF_1LB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_0LG0LD_1RE0LB_1RF---_1LA0RF_1RB1RG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_092_16 : ~halts (TM_from_str "1RB1RC_1LA1RF_0RG0RD_1LE0RB_1LF---_1RA0LF_1LB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_0LG0LD_1RE0LB_1RF---_1LA0RF_1RB1LA") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_092_17 : ~halts (TM_from_str "1RB1RC_1LA1RF_0RG0RD_1LE0RB_1LF---_1RA0LF_1LB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_0LG0LD_1RE0LB_1RF---_1LA0RF_1RB1LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_092_18 : ~halts (TM_from_str "1RB1RC_1LA1RF_0RG0RD_1LE0RB_1LF---_1RA0LF_1LC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_0LG0LD_1RE0LB_1RF---_1LA0RF_1RC0RC") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_092_19 : ~halts (TM_from_str "1RB1RC_1LA1RF_0RG0RD_1LE0RB_1LF---_1RA0LF_1LC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_0LG0LD_1RE0LB_1RF---_1LA0RF_1RC0RG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_092_20 : ~halts (TM_from_str "1RB1RC_1LA1RF_0RG0RD_1LE0RB_1LF---_1RA0LF_1LC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_0LG0LD_1RE0LB_1RF---_1LA0RF_1RC0LA") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_092_21 : ~halts (TM_from_str "1RB1RC_1LA1RF_0RG0RD_1LE0RB_1LF---_1RA0LF_1LC0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_0LG0LD_1RE0LB_1RF---_1LA0RF_1RC0LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_092_22 : ~halts (TM_from_str "1RB1RC_1LA1RF_0RG0RD_1LE0RB_1LF---_1RA0LF_1LC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_0LG0LD_1RE0LB_1RF---_1LA0RF_1RC1RG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_092_23 : ~halts (TM_from_str "1RB1RC_1LA1RF_0RG0RD_1LE0RB_1LF---_1RA0LF_1LC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_0LG0LD_1RE0LB_1RF---_1LA0RF_1RC1LA") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_092_24 : ~halts (TM_from_str "1RB1RC_1LA1RF_0RG0RD_1LE0RB_1LF---_1RA0LF_1LC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_0LG0LD_1RE0LB_1RF---_1LA0RF_1RC1LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
