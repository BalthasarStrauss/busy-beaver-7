(* SBC7_19922.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19922) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19922_00 : ~halts (TM_from_str "1RB1LF_1RC0LE_0RD0RD_1LE0RF_0LA1LC_0LB1LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0RE_0LD0LD_1RE0LF_0RA1RC_0RB1RG_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19922_01 : ~halts (TM_from_str "1RB1LF_1RC0LE_0RD0RD_1LE0RF_0LA1LC_0LB1LG_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0RE_0LD0LD_1RE0LF_0RA1RC_0RB1RG_1RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19922_02 : ~halts (TM_from_str "1RB1LF_1RC0LE_0RD0RE_1LE0RF_0LA1LC_0LB1LG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0RE_0LD0LE_1RE0LF_0RA1RC_0RB1RG_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19922_03 : ~halts (TM_from_str "1RB1LF_1RC0LE_0RD0RE_1LE0RF_0LA1LC_0LB1LG_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0RE_0LD0LE_1RE0LF_0RA1RC_0RB1RG_1RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F F E [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19922_04 : ~halts (TM_from_str "1RB1LF_1RC0LE_0RD1LF_1LE1RC_0LA0RF_0LB0LG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0RE_0LD1RF_1RE1LC_0RA0LF_0RB0RG_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19922_05 : ~halts (TM_from_str "1RB1LF_1RC0LE_0RD1LF_1LE1RC_0LA0RF_0LB1LG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0RE_0LD1RF_1RE1LC_0RA0LF_0RB1RG_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19922_06 : ~halts (TM_from_str "1RB1LF_1RC0LE_0RD1LG_1LE1RC_0LA0RF_0LB1LC_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0RE_0LD1RG_1RE1LC_0RA0LF_0RB1RC_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19922_07 : ~halts (TM_from_str "1RB1LF_1RC0LE_0RD1LG_1LE1RC_0LA0RF_0LB1LC_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0RE_0LD1RG_1RE1LC_0RA0LF_0RB1RC_---1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19922_08 : ~halts (TM_from_str "1RB1LF_1RC0LE_0RD1RE_1LE1RC_0LA0RF_0LB0LG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0RE_0LD1LE_1RE1LC_0RA0LF_0RB0RG_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19922_09 : ~halts (TM_from_str "1RB1LF_1RC0LE_0RD1RE_1LE1RC_0LA0RF_0LB0LG_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0RE_0LD1LE_1RE1LC_0RA0LF_0RB0RG_1RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19922_10 : ~halts (TM_from_str "1RB1LF_1RC0LE_0RD1RE_1LE1RC_0LA0RF_0LB0LG_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0RE_0LD1LE_1RE1LC_0RA0LF_0RB0RG_1LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19922_11 : ~halts (TM_from_str "1RB1LF_1RC0LE_0RD1RE_1LE1RC_0LA0RF_0LB1LG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0RE_0LD1LE_1RE1LC_0RA0LF_0RB1RG_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19922_12 : ~halts (TM_from_str "1RB1LF_1RC0LE_0RD1RE_1LE1RC_0LA0RG_0LB1LA_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0RE_0LD1LE_1RE1LC_0RA0LG_0RB1RA_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19922_13 : ~halts (TM_from_str "1RB1LF_1RC0LE_0RD1RE_1LE1RC_0LA1RC_0LB0LG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0RE_0LD1LE_1RE1LC_0RA1LC_0RB0RG_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19922_14 : ~halts (TM_from_str "1RB1LF_1RC0LE_0RD1RE_1LE1RC_0LA1RC_0LB0LG_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0RE_0LD1LE_1RE1LC_0RA1LC_0RB0RG_1RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
