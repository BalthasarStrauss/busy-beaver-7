(* SBC7_19245.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19245) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19245_00 : ~halts (TM_from_str "1RB0RG_1LC0RF_1LE0LD_0LC1RG_1LF0LA_0RA0RD_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LF_1RE0RD_0RC1LG_1RF0RA_0LA0LD_---1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D A [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19245_01 : ~halts (TM_from_str "1RB0RG_1LC0RF_1LE0LD_0RB0LB_1RF0RC_1RA1RB_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B F [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19245_02 : ~halts (TM_from_str "1RB0RG_1LC0RF_1LE0LD_0RD0LB_1LA---_1RA1RA_0RB0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19245_03 : ~halts (TM_from_str "1RB0RG_1LC0RF_1LE1LD_1LC---_1RB0LF_0LG0RA_0RB1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LF_1RE1RD_1RC---_1LB0RF_0RG0LA_0LB1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C F [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19245_04 : ~halts (TM_from_str "1RB0RG_1LC0RF_1LE1LD_1LC---_1RB0LF_0LG0RA_0RD1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LF_1RE1RD_1RC---_1LB0RF_0RG0LA_0LD1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C F [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_19245_05 : ~halts (TM_from_str "1RB0RG_1LC0RF_1RA0LD_0RE1LD_0LC0LB_1RA0LB_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat D A B [1] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_19245_06 : ~halts (TM_from_str "1RB0RG_1LC0RF_1RA0LD_0RE1LD_0LC0LB_1RA1LD_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A B [1] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_19245_07 : ~halts (TM_from_str "1RB0RG_1LC0RF_1RA0LD_0RE1LD_0LF0LB_1RA1LD_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A B [1] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_19245_08 : ~halts (TM_from_str "1RB0RG_1LC0RF_1RA1LD_0RE1LD_0RA0LF_1LB0RE_---0LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C G F [1] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_19245_09 : ~halts (TM_from_str "1RB0RG_1LC0RF_1RA1LD_0RE1LD_0RA0LF_1LB0RE_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C G F [1] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19245_10 : ~halts (TM_from_str "1RB0RG_1LC0RF_1RB0LD_0LE0LD_0RB1RB_1RA0LB_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19245_11 : ~halts (TM_from_str "1RB0RG_1LC0RF_1RB0LD_0LE0LD_0RB1RB_1RA0LD_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F G [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19245_12 : ~halts (TM_from_str "1RB0RG_1LC0RF_1RB0LD_0RE0LB_0LB1RA_1LD0LD_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19245_13 : ~halts (TM_from_str "1RB0RG_1LC0RF_1RB0LD_0RE0LD_0LB---_1RA0LB_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19245_14 : ~halts (TM_from_str "1RB0RG_1LC0RF_1RB0LD_0RE1LD_1LD0LB_1RA0LB_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.
