(* SBC7_16845.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16845) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=0 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_16845_00 : ~halts (TM_from_str "1RB1RD_0RC1LG_0RD---_1RE0LB_1LF0RF_0RA1LF_0LF1LD") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat F F D [1] [0] [0;1] [0] [1;1;0;0] [1;1;0;1] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_16845_01 : ~halts (TM_from_str "1RB1RD_0RC1LG_0RD0RB_1LE1RA_0LF0RG_0LA0RA_---0LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16845_02 : ~halts (TM_from_str "1RB1RD_0RC1LG_1LD1RA_0LE---_0RF0LB_0LA0RB_0LE0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16845_03 : ~halts (TM_from_str "1RB1RD_0RC1LG_1LD1RA_0LE---_0RF0LB_0LA0RB_0RE0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16845_04 : ~halts (TM_from_str "1RB1RD_0RC1LG_1LD1RA_0LE---_1RB0LF_0RC1LD_0RC0RG") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat F A G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16845_05 : ~halts (TM_from_str "1RB1RD_0RC1LG_1LD1RA_0LE---_1RB0LF_0RC1RD_0RG0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16845_06 : ~halts (TM_from_str "1RB1RD_0RC1LG_1LD1RA_0LE---_1RF0LB_0RC0RB_0LE0RF") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat B A B [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16845_07 : ~halts (TM_from_str "1RB1RD_0RC1LG_1LD1RA_0LE---_1RF0LB_0RC0RB_0RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16845_08 : ~halts (TM_from_str "1RB1RD_0RC1LG_1LD1RA_0LE---_1RF0LF_0RC1RD_0RG0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16845_09 : ~halts (TM_from_str "1RB1RD_0RC1LG_1LD1RA_0LE0RB_1RF0LF_0RC1LD_---0RD") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat F A B [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16845_10 : ~halts (TM_from_str "1RB1RD_0RC1LG_1LD1RE_0LE---_0RF0LB_0LA0RB_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16845_11 : ~halts (TM_from_str "1RB1RD_0RC1LG_1LD1RF_0LE0RB_1RB0LB_0RD1RD_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16845_12 : ~halts (TM_from_str "1RB1RD_0RC1LG_1LD1RF_0LE0RB_1RB0LB_0RD1RG_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B F B [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16845_13 : ~halts (TM_from_str "1RB1RD_0RC1LG_1RD1LE_1LC---_0RE1RF_0RG0LB_0LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16845_14 : ~halts (TM_from_str "1RB1RD_0RC1LG_1RD1RF_1LE---_0RC1LE_0RG0LB_0LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
