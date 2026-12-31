(* SBC7_17169.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17169) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17169_00 : ~halts (TM_from_str "1RB1RF_0RC1LA_1LD0RD_0LE1RB_1RB1LC_0LE0LG_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC1RA_1RD0LD_0RE1LB_1LB1RC_0RE0RG_---0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17169_01 : ~halts (TM_from_str "1RB1RF_0RC1LB_1RD0LE_1RE0RG_0LA0RB_1LB---_1RC0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C G [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_17169_02 : ~halts (TM_from_str "1RB1RF_0RC1LC_1RD1RA_1LB1LE_1RC0LD_0RC1RG_1LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C B [0] [0] [1;0] [0] [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17169_03 : ~halts (TM_from_str "1RB1RF_0RC1LD_0LD0RA_1RE---_1LC0LG_1LB0RG_0LB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC1RD_0RD0LA_1LE---_1RC0RG_1RB0LG_0RB1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D G [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17169_04 : ~halts (TM_from_str "1RB1RF_0RC1LD_0LD1RA_1RE0RG_1LE0LA_0LD---_0LC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17169_05 : ~halts (TM_from_str "1RB1RF_0RC1LD_0LD1RA_1RE0RG_1LE0LA_0LD---_0LF0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17169_06 : ~halts (TM_from_str "1RB1RF_0RC1LD_0LD1RA_1RE0RG_1LF---_0LD0LA_0LF0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_17169_07 : ~halts (TM_from_str "1RB1RF_0RC1LD_1LA0LG_0RE1RD_1LF0RA_1LC---_1LF0RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C E B [1] [0] [1;0] [0] [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17169_08 : ~halts (TM_from_str "1RB1RF_0RC1LD_1LA1RF_---0LE_1RB1LA_0RG0LE_0LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17169_09 : ~halts (TM_from_str "1RB1RF_0RC1LD_1LD1RA_0LE0RF_1RB0LB_0LD0RG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat B A G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17169_10 : ~halts (TM_from_str "1RB1RF_0RC1LD_1LD1RA_0LE0RF_1RB0LB_0LE0RG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat B A G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17169_11 : ~halts (TM_from_str "1RB1RF_0RC1LD_1LD1RA_0LE0RG_1RB0LF_0RC1RD_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17169_12 : ~halts (TM_from_str "1RB1RF_0RC1LD_1LD1RA_0LE0RG_1RF0LF_0RC1RD_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=0 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_17169_13 : ~halts (TM_from_str "1RB1RF_0RC1LD_1LD1RE_0LE0RA_1RB0LB_0RG---_1RA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat E C B [0] [0] [1;0;1;0] [0] [0;0;1;0;1;0] [1;0;1;0;1;0] [1;0;1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17169_14 : ~halts (TM_from_str "1RB1RF_0RC1LD_1LD1RE_0LE1LA_1RB0LB_0RC0RG_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat E C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
