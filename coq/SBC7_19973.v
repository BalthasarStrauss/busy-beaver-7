(* SBC7_19973.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19973) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_19973_00 : ~halts (TM_from_str "1RB1LG_1LC0RD_1LA1LD_0RE0LF_0LA1LC_0RA---_0LE0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LD_1RA1RD_0LE0RF_0RA1RC_0LA---_0RE0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D A E [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_19973_01 : ~halts (TM_from_str "1RB1LG_1LC0RD_1LA1LD_0RE0LF_0LA1LC_0RA---_0LE0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LD_1RA1RD_0LE0RF_0RA1RC_0LA---_0RE0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D A E [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_19973_02 : ~halts (TM_from_str "1RB1LG_1LC0RD_1LA1LD_0RE0LF_0LA1LC_0RA---_0LE1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LD_1RA1RD_0LE0RF_0RA1RC_0LA---_0RE1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D A E [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_19973_03 : ~halts (TM_from_str "1RB1LG_1LC0RD_1LA1LD_0RE0LF_1LB1LC_0RA---_0LE0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LD_1RA1RD_0LE0RF_1RB1RC_0LA---_0RE0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D A E [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_19973_04 : ~halts (TM_from_str "1RB1LG_1LC0RD_1LA1LD_0RE0LF_1LB1LC_0RA---_0LE0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LD_1RA1RD_0LE0RF_1RB1RC_0LA---_0RE0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D A E [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_19973_05 : ~halts (TM_from_str "1RB1LG_1LC0RD_1LA1LD_0RE0LF_1LB1LC_0RA---_0LE1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LD_1RA1RD_0LE0RF_1RB1RC_0LA---_0RE1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D A E [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_19973_06 : ~halts (TM_from_str "1RB1LG_1LC0RD_1LE0RD_0RC1RE_1RF0LA_0RB0RB_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F D B [0] [0] [1;0;1] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [1;0;1;1;0;1] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_19973_07 : ~halts (TM_from_str "1RB1LG_1LC0RD_1LF0LD_1RA1LE_0RE0LB_0RG---_1RG0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D A [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_19973_08 : ~halts (TM_from_str "1RB1LG_1LC0RD_1LF0LD_1RA1LE_0RE0LB_0RG0RA_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D A [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_19973_09 : ~halts (TM_from_str "1RB1LG_1LC0RD_1LF0LD_1RA1LE_0RE0LB_1RE---_1RG0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D A [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_19973_10 : ~halts (TM_from_str "1RB1LG_1LC0RD_1RA0LD_1RA1LE_0RE0LF_1LC---_1RG0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A B [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_19973_11 : ~halts (TM_from_str "1RB1LG_1LC0RD_1RA0LD_1RA1LE_0RE0LF_1LC0RA_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A B [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_19973_12 : ~halts (TM_from_str "1RB1LG_1LC0RD_1RA0LD_1RE1LF_1RB0RA_0RF0LB_---1RE") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat B E B [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19973_13 : ~halts (TM_from_str "1RB1LG_1LC0RD_1RD0LC_0RE1RG_0LB1RF_0RG---_0LA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_19973_14 : ~halts (TM_from_str "1RB1LG_1LC0RD_1RE0LD_0LE0LC_1RF1LA_0RA---_1RD0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LD_1LE0RD_0RE0RC_1LF1RA_0LA---_1LD0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D G [1] [0] [0;1;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;1;0;1;1] [1] [1;1;0;0] 15000%N. Qed.
