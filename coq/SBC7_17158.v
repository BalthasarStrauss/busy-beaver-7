(* SBC7_17158.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17158) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_17158_00 : ~halts (TM_from_str "1RB1RF_0RC0LD_1RD1RA_1LE1LD_1RC1RB_0RC0RG_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G F [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1010 d1a=- *)
Lemma sbc7_17158_01 : ~halts (TM_from_str "1RB1RF_0RC0LD_1RD1RG_1LE0LA_0LF0LD_0RB1RF_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B G [1] [0] [0;1] [0] [1;1;0;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=111 d1=110 d1a=- *)
Lemma sbc7_17158_02 : ~halts (TM_from_str "1RB1RF_0RC0LE_1LD0RA_0LE1LG_1RF0LC_1RA0RB_---1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [1] [1] [0] [1] [1;1;1] [1;1;0] [1;1;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=011 d1=010 d1a=- *)
Lemma sbc7_17158_03 : ~halts (TM_from_str "1RB1RF_0RC0LE_1LD0RF_0LE1RB_1RF0LC_1RG---_0RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D F E [1] [1] [0] [1] [0;1;1] [0;1;0] [0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17158_04 : ~halts (TM_from_str "1RB1RF_0RC0LE_1LD1RA_0RB0LA_0RF0RD_0LG---_1RC0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17158_05 : ~halts (TM_from_str "1RB1RF_0RC0LE_1LD1RA_0RB0LA_1RC0RD_0LG---_0RC0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17158_06 : ~halts (TM_from_str "1RB1RF_0RC0LE_1LD1RA_0RB0LF_0RF0RD_1LE1LG_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_17158_07 : ~halts (TM_from_str "1RB1RF_0RC0LE_1LD1RA_0RB0LG_0LA0RD_0RG---_1LE1LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B A [1] [0] [0;1] [0] [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_17158_08 : ~halts (TM_from_str "1RB1RF_0RC0LE_1RD0LE_1LC0RG_0LF1RB_0RD0LB_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F G F [0] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=111000 d1=111010 d1a=- *)
Lemma sbc7_17158_09 : ~halts (TM_from_str "1RB1RF_0RC0LE_1RD0RB_1LB1RA_0LA---_0LG0RF_0LD1LF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G C D [0] [0] [1;0;0] [0] [1;1;1;0;0;0] [1;1;1;0;1;0] [1;0;0;1;0;0] (@nil Sym) [1;0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_17158_10 : ~halts (TM_from_str "1RB1RF_0RC0LE_1RD0RB_1LB1RA_0LA1LF_0LE0LG_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [0;1;0] [0] [0;0;1;1;1;0] [1;0;1;1;1;0] [0;1;0;0;1;0] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_17158_11 : ~halts (TM_from_str "1RB1RF_0RC0LE_1RD0RB_1LB1RA_0LA1LF_0LE0RG_---0LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [0;1;0] [0] [0;0;1;1;1;0] [1;0;1;1;1;0] [0;1;0;0;1;0] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_17158_12 : ~halts (TM_from_str "1RB1RF_0RC0LE_1RD0RG_1LE0RA_1RC1LF_0LD0RF_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC0RE_1LD0LG_1RE0LA_1LC1RF_0RD0LF_1LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_17158_13 : ~halts (TM_from_str "1RB1RF_0RC0LE_1RD1LC_1LB0RG_0LF1RB_0RD0LB_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F G F [0] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_17158_14 : ~halts (TM_from_str "1RB1RF_0RC0LE_1RD1RB_0LE1RA_1LC1LE_0RD0RG_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G F [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.
