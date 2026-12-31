(* SBC7_19151.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19151) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19151_00 : ~halts (TM_from_str "1RB0RF_1LC1RG_0LE0LD_1LB1LC_1RF1LC_0RB---_0RA0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19151_01 : ~halts (TM_from_str "1RB0RF_1LC1RG_0LE0LD_1LB1LC_1RF1RD_0RB---_0RA0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19151_02 : ~halts (TM_from_str "1RB0RF_1LC1RG_0LE0LD_1LB1RF_1RE1LC_0RB---_0RA0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G F [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_19151_03 : ~halts (TM_from_str "1RB0RF_1LC1RG_0LG0LD_1LE0LD_1RF1LG_---0LB_0RA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LG_0RG0RD_1RE0RD_1LF1RG_---0RB_0LA0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D B [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_19151_04 : ~halts (TM_from_str "1RB0RF_1LC1RG_0LG0LD_1LE0LD_1RF1LG_---1LB_0RA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LG_0RG0RD_1RE0RD_1LF1RG_---1RB_0LA0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D B [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_19151_05 : ~halts (TM_from_str "1RB0RF_1LC1RG_0LG0LD_1LE0LD_1RF1LG_---1RC_0RA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LG_0RG0RD_1RE0RD_1LF1RG_---1LC_0LA0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D B [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19151_06 : ~halts (TM_from_str "1RB0RF_1LC1RG_0LG0RD_0LB1RE_0LA---_0RB0RD_1RF0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19151_07 : ~halts (TM_from_str "1RB0RF_1LC1RG_0LG0RD_0RB1LE_0RA0RC_0LB---_1RD0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19151_08 : ~halts (TM_from_str "1RB0RF_1LC1RG_0LG1RD_0LB1LE_---0RA_0RB0RD_1RF0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19151_09 : ~halts (TM_from_str "1RB0RF_1LC1RG_0RA0LD_1LE---_1RA0LF_0LC0LB_0LA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LG_0LA0RD_1RE---_1LA0RF_0RC0RB_0RA1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_19151_10 : ~halts (TM_from_str "1RB0RF_1LC1RG_0RG0LD_1LE1LC_1RA1RC_0LE---_0RA1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19151_11 : ~halts (TM_from_str "1RB0RF_1LC1RG_1LE0LD_0LC---_1LF0LA_1RB1RE_1LA1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1LG_1RE0RD_0RC---_1RF0RA_1LB1LE_1RA1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D A [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19151_12 : ~halts (TM_from_str "1RB0RF_1LC1RG_1LE0LD_1LE---_0LF1LE_1RA1RG_0RC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G F [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_19151_13 : ~halts (TM_from_str "1RB0RF_1LC1RG_1RA0LD_1LE1LC_0RA1RC_0LC---_0RA1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A B [0] [0] [1;0] [0] [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_19151_14 : ~halts (TM_from_str "1RB0RF_1LC1RG_1RA0LD_1LE1LC_0RD1RC_0LC---_0RA0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.
