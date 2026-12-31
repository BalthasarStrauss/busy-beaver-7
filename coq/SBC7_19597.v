(* SBC7_19597.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19597) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=101110 d1=100110 d1a=1 *)
Lemma sbc7_19597_00 : ~halts (TM_from_str "1RB1LD_1LC0RF_1LE0RA_0LB---_0LF0LA_1RE0RG_1RB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LF_1RE0LA_0RB---_0RF0RA_1LE0LG_1LB0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B B A [1] [0] [0;0;1] [0] [1;0;1;1;1;0] [1;0;0;1;1;0] [0;0;1;0;0;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_19597_01 : ~halts (TM_from_str "1RB1LD_1LC0RF_1LE0RA_0LC---_1RB0LF_1LC1RG_0LC1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LF_1RE0LA_0RC---_1LB0RF_1RC1LG_0RC1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C E [1] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19597_02 : ~halts (TM_from_str "1RB1LD_1LC0RF_1LE0RA_0LC0RG_1LF0LG_1RB0RA_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LF_1RE0LA_0RC0LG_1RF0RG_1LB0LA_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat B C G [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_19597_03 : ~halts (TM_from_str "1RB1LD_1LC0RF_1LE0RA_0LC0RG_1RB0LF_1LC1RD_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LF_1RE0LA_0RC0LG_1LB0RF_1RC1LD_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G C E [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_19597_04 : ~halts (TM_from_str "1RB1LD_1LC0RF_1LE0RA_0LC1RG_1RB0LF_1LC1RD_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LF_1RE0LA_0RC1LG_1LB0RF_1RC1LD_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G C E [1] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_19597_05 : ~halts (TM_from_str "1RB1LD_1LC0RF_1LE0RA_0LC1RG_1RB0LF_1LC1RD_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LF_1RE0LA_0RC1LG_1LB0RF_1RC1LD_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G C E [1] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19597_06 : ~halts (TM_from_str "1RB1LD_1LC0RF_1RC0RA_0LE0RC_1LC0LB_1RA0RG_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19597_07 : ~halts (TM_from_str "1RB1LD_1LC0RF_1RC0RA_0LE0RC_1LC0LB_1RA1RG_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19597_08 : ~halts (TM_from_str "1RB1LD_1LC0RF_1RC0RA_0LE0RC_1LC0LE_1RA0RG_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B A [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19597_09 : ~halts (TM_from_str "1RB1LD_1LC0RF_1RC0RA_0LE0RC_1LC0LE_1RA1RG_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19597_10 : ~halts (TM_from_str "1RB1LD_1LC0RF_1RC0RA_0LE0RC_1LC0LE_1RA1RG_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19597_11 : ~halts (TM_from_str "1RB1LD_1LC0RF_1RC0RA_0LE0RC_1LC0LG_1RA0LB_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B A [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19597_12 : ~halts (TM_from_str "1RB1LD_1LC0RF_1RC0RA_0LE0RC_1LC0LG_1RA0LE_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B A [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19597_13 : ~halts (TM_from_str "1RB1LD_1LC0RF_1RC0RA_0LE0RC_1LC0LG_1RA0LG_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B A [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19597_14 : ~halts (TM_from_str "1RB1LD_1LC0RF_1RC0RA_0LE0RC_1LC0LG_1RA1RD_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
