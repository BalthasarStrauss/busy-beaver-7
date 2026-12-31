(* SBC7_18744.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18744) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_18744_00 : ~halts (TM_from_str "1RB0LG_0LB1RC_1RD---_1LE0RA_0RG0LF_1RA0LG_1LE1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B D [0] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_18744_01 : ~halts (TM_from_str "1RB0LG_0LC---_---1LD_1LE0LB_1RF1RA_1LD1RG_0RE0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G F [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_18744_02 : ~halts (TM_from_str "1RB0LG_0LC---_0LC1LD_1LE0LC_1RF1RA_1LD1RG_0RE0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G F [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_18744_03 : ~halts (TM_from_str "1RB0LG_0LC---_0LE0RD_1LC1RE_1RF0LA_0RD0RG_0RD1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D F [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18744_04 : ~halts (TM_from_str "1RB0LG_0LC---_0RD0LB_1RE1LF_0RF0LA_1LG0RG_0LD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC---_0LD0RB_1LE1RF_0LF0RA_1RG0LG_0RD0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_18744_05 : ~halts (TM_from_str "1RB0LG_0LC---_0RF1RD_0RE0LD_1LF1RG_0LA0RA_1RC0LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D A G [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_18744_06 : ~halts (TM_from_str "1RB0LG_0LC---_0RF1RD_0RE1LF_1LF1RG_0LA0RA_1RC0LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D A G [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18744_07 : ~halts (TM_from_str "1RB0LG_0LC---_1LA0RD_0RE0LF_0LF1RG_1RC0RA_1RD0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G B [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18744_08 : ~halts (TM_from_str "1RB0LG_0LC---_1LD0LC_1RE0LC_1RF0RF_1RG1LG_0RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat D F E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18744_09 : ~halts (TM_from_str "1RB0LG_0LC---_1LD1RC_1RE0LC_0LC1RF_1RG1RA_0RD0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C G A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18744_10 : ~halts (TM_from_str "1RB0LG_0LC---_1LD1RC_1RE0LC_0RB1RF_1RG1RA_0RD0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C G A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18744_11 : ~halts (TM_from_str "1RB0LG_0LC---_1LD1RC_1RE0LC_1LD1RF_1RG1RA_0RD0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C G A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18744_12 : ~halts (TM_from_str "1RB0LG_0LC---_1LE1RD_1LE1RF_1RD0LC_1RG1RA_0RE0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C G A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18744_13 : ~halts (TM_from_str "1RB0LG_0LC---_1RD1LC_1RF0RE_1RF1LB_1RA0RG_0RD0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18744_14 : ~halts (TM_from_str "1RB0LG_0LC---_1RE0LD_0RE1RF_1LF0RB_0RA0RD_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.
