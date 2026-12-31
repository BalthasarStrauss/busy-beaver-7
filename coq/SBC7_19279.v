(* SBC7_19279.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19279) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_19279_00 : ~halts (TM_from_str "1RB0RG_1RC1LC_1LD0RA_1RG0LE_---0LF_1LD1RF_0LA1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_19279_01 : ~halts (TM_from_str "1RB0RG_1RC1LC_1LD0RA_1RG0LE_---0LF_1LD1RF_0LA1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1101 *)
Lemma sbc7_19279_02 : ~halts (TM_from_str "1RB0RG_1RC1LD_0LB---_1RE1LD_1RA0RF_0LG1LC_0RE0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1;1;0;1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19279_03 : ~halts (TM_from_str "1RB0RG_1RC1LD_0RD1LA_1LE0RE_0LB0LF_0RB---_0LE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC1RD_0LD1RA_1RE0LE_0RB0RF_0LB---_0RE0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100110 d1=010110 d1a=01 *)
Lemma sbc7_19279_04 : ~halts (TM_from_str "1RB0RG_1RC1LD_1LB0LE_1RF0RC_1LC1RC_---0RA_1RA1RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B G A [1] [0] [1;0;1] [0] [1;0;0;1;1;0] [0;1;0;1;1;0] [1;0;1;1;0;1] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=011101 d1=111101 d1a=1 *)
Lemma sbc7_19279_05 : ~halts (TM_from_str "1RB0RG_1RC1LD_1LB0LE_1RF0RC_1LC1RC_---1RA_1RA1RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D A F [1] [1] [1;1;0] [1] [0;1;1;1;0;1] [1;1;1;1;0;1] [1;1;0;1;1;0] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_19279_06 : ~halts (TM_from_str "1RB0RG_1RC1LD_1LB0RA_1LE0RE_0LF0LF_0LC1LA_---0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C G [1] [0] [1] [0] [0;0;1;1;0;1] [0;0;1;0;0;1] [1;0;0;0;1;1] (@nil Sym) [0;0;1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=10001 d1=10101 d1a=101 *)
Lemma sbc7_19279_07 : ~halts (TM_from_str "1RB0RG_1RC1LD_1LB0RA_1LE1RE_1RB0LF_---0LC_1RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C B [0] [1] [1] [1] [1;0;0;0;1] [1;0;1;0;1] [1;1;1;0;0] [1;0;1] [1;1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=10001 d1=10101 d1a=101 *)
Lemma sbc7_19279_08 : ~halts (TM_from_str "1RB0RG_1RC1LD_1LB0RA_1LE1RE_1RB0LF_---0LC_1RE0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C B [0] [1] [1] [1] [1;0;0;0;1] [1;0;1;0;1] [1;1;1;0;0] [1;0;1] [1;1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=10001 d1=10101 d1a=101 *)
Lemma sbc7_19279_09 : ~halts (TM_from_str "1RB0RG_1RC1LD_1LB0RA_1LE1RE_1RE0LF_---0LC_1RE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C E [0] [1] [1] [1] [1;0;0;0;1] [1;0;1;0;1] [1;1;1;0;0] [1;0;1] [1;1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=101 d1a=1 *)
Lemma sbc7_19279_10 : ~halts (TM_from_str "1RB0RG_1RC1LD_1LB1RA_1LF0RE_0LF0LE_0RF1LB_---0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A C [1] [1] [1] [1] [0;0;1] [1;0;1] [1;1;1] [1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_19279_11 : ~halts (TM_from_str "1RB0RG_1RC1LE_0LD0LA_---1LB_0LF1RG_0RA0LB_1RF1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC1RE_0RD0RA_---1RB_0RF1LG_0LA0RB_1LF1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B E [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=001111 d1=001101 d1a=- *)
Lemma sbc7_19279_12 : ~halts (TM_from_str "1RB0RG_1RC1LE_0RD0LD_1LE0RA_1LB1LF_0LG---_0LA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC1RE_0LD0RD_1RE0LA_1RB1RF_0RG---_0RA0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B E F [1] [1] [0;1;0] [1] [0;0;1;1;1;1] [0;0;1;1;0;1] [0;1;0;0;1;1] (@nil Sym) [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19279_13 : ~halts (TM_from_str "1RB0RG_1RC1LE_0RD0RD_1RE1RA_1LB1RF_---0LB_1LA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B D G [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_19279_14 : ~halts (TM_from_str "1RB0RG_1RC1LE_1LD---_1RG0RE_1LA0LF_0LD1LC_1RE1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E G [0] [1] [0;1] [1] [0;1;0;1] [1;1;0;1] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
