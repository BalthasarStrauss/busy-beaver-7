(* SBC7_17349.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17349) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_17349_00 : ~halts (TM_from_str "1RB1RG_1RC1LD_0LB1LC_1RA0LE_1LF0RG_0RC0RA_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A D [0] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=111010 d1a=1 *)
Lemma sbc7_17349_01 : ~halts (TM_from_str "1RB1RG_1RC1LD_0LD0RF_0LE1LD_1RF1LE_0RA0LF_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A F [0] [0] [1;1;0] [0] [0;1;1;0;1;0] [1;1;1;0;1;0] [1;1;0;1;1;0] [1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_17349_02 : ~halts (TM_from_str "1RB1RG_1RC1LD_1LB0RA_---1LE_1RF0LG_1LD1RF_0LC1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC1RD_1RB0LA_---1RE_1LF0RG_1RD1LF_0RC1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F G E [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_17349_03 : ~halts (TM_from_str "1RB1RG_1RC1LD_1LB0RF_1LA1RE_0LC0LE_0RA0RC_---1LF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D C F [1] [0] [1] [0] [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;0;0;0;1] (@nil Sym) [0;1;1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=1101 d1=0101 d1a=01 *)
Lemma sbc7_17349_04 : ~halts (TM_from_str "1RB1RG_1RC1LD_1LB0RG_1LF0RE_---0LF_1LB1LC_1RA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C D G [1] [0] [1] [0] [1;1;0;1] [0;1;0;1] [1;1;1;1] [0;1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17349_05 : ~halts (TM_from_str "1RB1RG_1RC1LD_1RD---_0LE0RF_1RF1LD_0RA0LC_1LA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat D G F [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1011 d1a=1011 *)
Lemma sbc7_17349_06 : ~halts (TM_from_str "1RB1RG_1RC1LD_1RD---_1LE0RA_0LB1LF_0RA0RA_0RD0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D B [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;1] [1;0;1;0] [1;0;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1011 d1a=1011 *)
Lemma sbc7_17349_07 : ~halts (TM_from_str "1RB1RG_1RC1LD_1RD---_1LE0RA_0LB1LF_1RB0RE_0RD0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D B [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;1] [1;0;1;0] [1;0;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1011 d1a=1011 *)
Lemma sbc7_17349_08 : ~halts (TM_from_str "1RB1RG_1RC1LD_1RD---_1LE0RA_0LB1LF_1RB1RB_0RD0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D B [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;1] [1;0;1;0] [1;0;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1011 d1a=1011 *)
Lemma sbc7_17349_09 : ~halts (TM_from_str "1RB1RG_1RC1LD_1RD---_1LE0RA_0LB1LF_1RE1RB_0RD0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D B [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;1] [1;0;1;0] [1;0;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17349_10 : ~halts (TM_from_str "1RB1RG_1RC1LD_1RD0LF_1RE0RD_1LC0RA_1LC1RG_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C D A [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_17349_11 : ~halts (TM_from_str "1RB1RG_1RC1LD_1RD1RE_0RE0LF_1LA0RG_1RB1LF_---0RC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F G E [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17349_12 : ~halts (TM_from_str "1RB1RG_1RC1LE_0LD---_0RF0LB_1LF0LB_1RA0RB_0RD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F G A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1101 d1=0101 d1a=01 *)
Lemma sbc7_17349_13 : ~halts (TM_from_str "1RB1RG_1RC1LE_0RD---_0LE1RD_0LB1RF_0RA1LF_1RD0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D G [1] [1] [0;1] [1] [1;1;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=011000 d1=111000 d1a=1 *)
Lemma sbc7_17349_14 : ~halts (TM_from_str "1RB1RG_1RC1LE_0RD---_1RE0RF_0LB0LE_0RA1RA_1LF0RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B D A [0] [0] [1;0;1;0] [0] [0;1;1;0;0;0] [1;1;1;0;0;0] [1;0;1;0;1;0] [1] [0;0;0] 15000%N. Qed.
