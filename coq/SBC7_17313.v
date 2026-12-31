(* SBC7_17313.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17313) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_17313_00 : ~halts (TM_from_str "1RB1RG_1LC0RF_1LD1LB_1RE0LE_1RB1RE_1RA0LB_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B B A [1] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17313_01 : ~halts (TM_from_str "1RB1RG_1LC0RF_1LE0LD_0LC---_1LF0LA_0RA0RG_0LC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LF_1RE0RD_0RC---_1RF0RA_0LA0LG_0RC0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D A [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17313_02 : ~halts (TM_from_str "1RB1RG_1LC0RF_1LE0LD_0RB0LB_1RF0RC_1RA1RB_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B F [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17313_03 : ~halts (TM_from_str "1RB1RG_1LC0RF_1LE0LD_0RB0LB_1RF1LE_1RA1RB_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B F [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17313_04 : ~halts (TM_from_str "1RB1RG_1LC0RF_1LE0LD_0RB0LG_1RF0RC_1RA1RB_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B F [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=101100 d1=101101 d1a=- *)
Lemma sbc7_17313_05 : ~halts (TM_from_str "1RB1RG_1LC0RF_1RA0LD_0LE1LD_1RF1LC_0RC0RC_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C F G [1] [0] [0;0;1] [0] [1;0;1;1;0;0] [1;0;1;1;0;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_17313_06 : ~halts (TM_from_str "1RB1RG_1LC0RF_1RA1LD_0LE1LD_1RF---_1LB0RG_0RA0LF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C G F [1] [1] [1;0;1] [1] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_17313_07 : ~halts (TM_from_str "1RB1RG_1LC0RF_1RA1RD_0LE1LD_1RF---_1LB0RG_0RA0LF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C G F [1] [1] [1;0;1] [1] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_17313_08 : ~halts (TM_from_str "1RB1RG_1LC0RF_1RA1RD_1LE1LD_0RF---_1LB0RG_0RA0LF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C G F [1] [1] [1;0;1] [1] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=011010 d1=010010 d1a=- *)
Lemma sbc7_17313_09 : ~halts (TM_from_str "1RB1RG_1LC0RF_1RB0RD_1LE0LD_0LB0LC_1RA---_1RE0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LF_1LB0LD_1RE0RD_0RB0RC_1LA---_1LE0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E C E [1] [1] [1;1;0] [1] [0;1;1;0;1;0] [0;1;0;0;1;0] [1;1;0;1;1;0] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_17313_10 : ~halts (TM_from_str "1RB1RG_1LC0RF_1RC1RD_1RA1LE_0RA0LD_1RA0LB_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_17313_11 : ~halts (TM_from_str "1RB1RG_1LC0RF_1RD1LD_1RE1RG_---1LB_0RG0LB_1RA0LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C F G [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17313_12 : ~halts (TM_from_str "1RB1RG_1LC0RF_1RE0LD_0LC1RB_1RA0RA_1LC0RD_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17313_13 : ~halts (TM_from_str "1RB1RG_1LC0RF_1RE0LD_0LC1RB_1RA0RA_1LC0RD_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17313_14 : ~halts (TM_from_str "1RB1RG_1LC0RF_1RE0LD_0LC1RB_1RA0RA_1LC0RD_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.
