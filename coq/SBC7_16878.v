(* SBC7_16878.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16878) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16878_00 : ~halts (TM_from_str "1RB1RD_1LC1RF_0LE0RD_0RB0LD_1RD1RG_0RC1RG_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F D [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16878_01 : ~halts (TM_from_str "1RB1RD_1LC1RF_0LE0RD_0RB1RC_1RD0LD_0RC1RG_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16878_02 : ~halts (TM_from_str "1RB1RD_1LC1RF_0LF0RA_0LD0RE_0RB---_1RG0LG_0RB1LC") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat F B G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16878_03 : ~halts (TM_from_str "1RB1RD_1LC1RF_0LF0RA_0LE---_0RB0RE_1RG0LG_0RB1LC") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat F B G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16878_04 : ~halts (TM_from_str "1RB1RD_1LC1RF_0LF0RA_0LE0RG_1RG0LB_0RD1LC_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F G [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16878_05 : ~halts (TM_from_str "1RB1RD_1LC1RF_0LF0RA_0LE0RG_1RG1LC_0RD0LA_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16878_06 : ~halts (TM_from_str "1RB1RD_1LC1RF_0LF0RA_1LD0RE_---0RB_1RG0LG_0RB1LC") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat F B G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16878_07 : ~halts (TM_from_str "1RB1RD_1LC1RF_0LF0RA_1RE---_0RB1RC_0RG0LE_0LD0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16878_08 : ~halts (TM_from_str "1RB1RD_1LC1RF_0LF1RA_1RE---_0RB1RC_0RG0LE_0LD0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_16878_09 : ~halts (TM_from_str "1RB1RD_1LC1RF_1LA1RA_1RE0LF_1LD0RG_0LE0RB_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=001111 d1=001010 d1a=- *)
Lemma sbc7_16878_10 : ~halts (TM_from_str "1RB1RD_1LC1RF_1LD0RA_0RB0LE_0LB---_0LC0LG_0RF1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC1LF_1RD0LA_0LB0RE_0RB---_0RC0RG_0LF1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B C B [1] [1] [0;1;0] [1] [0;0;1;1;1;1] [0;0;1;0;1;0] [0;1;0;0;1;0] (@nil Sym) [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16878_11 : ~halts (TM_from_str "1RB1RD_1LC1RF_1RA0LB_1RE0RG_0RC0RD_1LC---_0LC1RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16878_12 : ~halts (TM_from_str "1RB1RD_1LC1RF_1RA0LB_1RE0RG_0RC0RD_1LC---_0LG1RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16878_13 : ~halts (TM_from_str "1RB1RD_1LC1RF_1RA0LB_1RE0RG_0RC0RD_1LC---_1LA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16878_14 : ~halts (TM_from_str "1RB1RD_1LC1RF_1RA0LB_1RE0RG_0RC0RD_1LC---_1LD1RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.
