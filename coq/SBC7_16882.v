(* SBC7_16882.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16882) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_16882_00 : ~halts (TM_from_str "1RB1RD_1RC---_0RD1LF_1LE1RA_0LF0RG_0LA0RE_1RC0LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [1] [0;1;0] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16882_01 : ~halts (TM_from_str "1RB1RD_1RC---_0RD1RA_0LE0RF_1RF1LD_0RG0LG_1LD1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16882_02 : ~halts (TM_from_str "1RB1RD_1RC---_0RD1RD_1RE0RG_0LE0LF_0LA1LF_1RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_16882_03 : ~halts (TM_from_str "1RB1RD_1RC---_1LA0RB_0LF0RE_1LD0RA_1LG0LF_0LA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F B C [0] [1] [0;1;0] [1] [0;0;1;0;1;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_16882_04 : ~halts (TM_from_str "1RB1RD_1RC---_1LA0RB_0LG0RE_1LF0RA_0LA0RC_1LF0LG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G B C [0] [1] [0;1;0] [1] [0;0;1;0;1;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_16882_05 : ~halts (TM_from_str "1RB1RD_1RC---_1LA1RE_1RA1LE_0RG0LF_0LD1RF_1RC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C G [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=1 qR=0 d0=000000 d1=001000 d1a=1 *)
Lemma sbc7_16882_06 : ~halts (TM_from_str "1RB1RD_1RC---_1LC1RA_1RE0LF_1LD0RG_1LE0LD_1LB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC---_1RC1LA_1LE0RF_1RD0LG_1RE0RD_1RB0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat C F D [1] [0] [1] [0] [0;0;0;0;0;0] [0;0;1;0;0;0] [1;1;1;1;1;1] [1] [0;0;0;0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_16882_07 : ~halts (TM_from_str "1RB1RD_1RC---_1LD1LG_1LE0RA_1LF1RE_0RA1LG_1LC0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC---_1RD1RG_1RE0LA_1RF1LE_0LA1RG_1RC0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E G C [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16882_08 : ~halts (TM_from_str "1RB1RD_1RC---_1RD0LD_0RE0LD_1LF1RG_0LC0RD_0RF1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16882_09 : ~halts (TM_from_str "1RB1RD_1RC---_1RD0RA_0RE0RC_1RF0LG_0LE1RC_1LE1RG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G D A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_16882_10 : ~halts (TM_from_str "1RB1RD_1RC---_1RD0RF_0LE1RG_0LA0RF_1LD1RD_0RB0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D C [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=111110 d1=111111 d1a=- *)
Lemma sbc7_16882_11 : ~halts (TM_from_str "1RB1RD_1RC---_1RD0RG_1RE0RA_0LF0LF_1RA1LG_0LA0LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G A G [1] [0] [0;0;1] [0] [1;1;1;1;1;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=111110 d1=111111 d1a=- *)
Lemma sbc7_16882_12 : ~halts (TM_from_str "1RB1RD_1RC---_1RD1RB_1RE0RA_0LF0LF_1RA1LG_0LA0LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G A B [1] [0] [0;0;1] [0] [1;1;1;1;1;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16882_13 : ~halts (TM_from_str "1RB1RD_1RC---_1RD1RD_0RE0RG_1LF0LE_0LA1LF_1RC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16882_14 : ~halts (TM_from_str "1RB1RD_1RC---_1RD1RD_1RE0RG_0LF0LF_0LA1LF_1RC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.
