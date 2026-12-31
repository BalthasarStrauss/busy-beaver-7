(* SBC7_16604.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16604) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_16604_00 : ~halts (TM_from_str "1RB1RA_1LC0RF_0LD1LD_1RA1RE_1RC0LF_0RC0RG_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [1] [1] [0;1] [1] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_16604_01 : ~halts (TM_from_str "1RB1RA_1LC0RF_0LE0LD_0LB0RD_1RF0RD_0RA0RG_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16604_02 : ~halts (TM_from_str "1RB1RA_1LC0RF_0RA0LD_1LE1LD_1LA0LF_0LC1LG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LF_0LA0RD_1RE1RD_1RA0RF_0RC1RG_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16604_03 : ~halts (TM_from_str "1RB1RA_1LC0RF_0RA0LD_1RE1RD_0LF---_0LC1LG_0LB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LF_0LA0RD_1LE1LD_0RF---_0RC1RG_0RB0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16604_04 : ~halts (TM_from_str "1RB1RA_1LC0RF_0RA1LD_1RE0LG_0LB0LF_0LC1LE_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LF_0LA1RD_1LE0RG_0RB0RF_0RC1RE_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16604_05 : ~halts (TM_from_str "1RB1RA_1LC0RF_0RA1LD_1RE0LG_0LB0LF_0LC1LE_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LF_0LA1RD_1LE0RG_0RB0RF_0RC1RE_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_16604_06 : ~halts (TM_from_str "1RB1RA_1LC0RF_1LE0LD_0LB0RD_1RA---_0RA1RG_1LG0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_16604_07 : ~halts (TM_from_str "1RB1RA_1LC0RF_1LF0LD_0LE0LG_0LB---_1RA0RD_1LC0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A B [1] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1101 d1a=11 *)
Lemma sbc7_16604_08 : ~halts (TM_from_str "1RB1RA_1LC0RF_1RA0LD_0LB1LE_1LF0LB_0RA0LG_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [1;0;0;1] [1;1;0;1] [1;0;1;0] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1101 d1a=11 *)
Lemma sbc7_16604_09 : ~halts (TM_from_str "1RB1RA_1LC0RF_1RA0LD_0LB1LE_1LF0LB_0RA1LG_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [1;0;0;1] [1;1;0;1] [1;0;1;0] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001111 d1=001101 d1a=- *)
Lemma sbc7_16604_10 : ~halts (TM_from_str "1RB1RA_1LC0RF_1RA0LD_0LE0LF_0RF---_1LG0RC_1LC1RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D A B [0] [1] [1;1;0] [1] [0;0;1;1;1;1] [0;0;1;1;0;1] [1;1;0;1;1;0] (@nil Sym) [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001111 d1=001101 d1a=- *)
Lemma sbc7_16604_11 : ~halts (TM_from_str "1RB1RA_1LC0RF_1RA0LD_1LE0LF_1LC---_1LG0RC_1LC1RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D A B [0] [1] [1;1;0] [1] [0;0;1;1;1;1] [0;0;1;1;0;1] [1;1;0;1;1;0] (@nil Sym) [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_16604_12 : ~halts (TM_from_str "1RB1RA_1LC0RF_1RA0LD_1LE1RB_1LC---_0RC0RG_1RD0RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D B D [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=11 *)
Lemma sbc7_16604_13 : ~halts (TM_from_str "1RB1RA_1LC0RF_1RC0LD_1LE1LC_1RF1RE_1RA0RG_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [1;1;0;1] [1;1;1;1] [1;0;1;0] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=11 *)
Lemma sbc7_16604_14 : ~halts (TM_from_str "1RB1RA_1LC0RF_1RC0LD_1LE1LC_1RF1RE_1RA1RG_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [1;1;0;1] [1;1;1;1] [1;0;1;0] [1;1] [1;0;1] 15000%N. Qed.
