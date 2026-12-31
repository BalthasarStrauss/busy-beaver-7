(* SBC7_13914.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13914) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_13914_00 : ~halts (TM_from_str "1RB0LE_0RC0RD_1LD1RA_0LA1RF_0RF1LD_1LD0RG_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_13914_01 : ~halts (TM_from_str "1RB0LE_0RC0RD_1LD1RA_0LA1RF_0RF1LD_1LG0RA_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_13914_02 : ~halts (TM_from_str "1RB0LE_0RC0RD_1LD1RA_0LA1RF_0RF1LD_1LG0RA_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat A C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_13914_03 : ~halts (TM_from_str "1RB0LE_0RC0RD_1LD1RA_0LA1RF_0RF1LD_1RG0RA_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_13914_04 : ~halts (TM_from_str "1RB0LE_0RC0RD_1LD1RA_0LA1RF_0RF1LD_1RG0RA_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=01 *)
Lemma sbc7_13914_05 : ~halts (TM_from_str "1RB0LE_0RC0RD_1LD1RA_0LA1RG_0LF1LD_0RB0RD_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A D [0] [1] [0;1] [1] [0;1;1;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=0111 d1=0101 d1a=01 *)
Lemma sbc7_13914_06 : ~halts (TM_from_str "1RB0LE_0RC0RD_1LD1RA_0LA1RG_0LF1LD_0RB1RB_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat E A D [0] [1] [0;1] [1] [0;1;1;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=0111 d1=0101 d1a=0101 *)
Lemma sbc7_13914_07 : ~halts (TM_from_str "1RB0LE_0RC0RD_1LD1RA_0LA1RG_0LF1LD_1RC1RB_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat E A D [0] [1] [0;1] [1] [0;1;1;1] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_13914_08 : ~halts (TM_from_str "1RB0LE_0RC0RD_1LD1RA_0LA1RG_0RF1LD_0LB---_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_13914_09 : ~halts (TM_from_str "1RB0LE_0RC0RD_1LD1RA_0LA1RG_0RF1LD_0LB---_1RF0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_13914_10 : ~halts (TM_from_str "1RB0LE_0RC0RD_1LD1RA_0LA1RG_0RF1LD_1LD---_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_13914_11 : ~halts (TM_from_str "1RB0LE_0RC0RD_1LD1RA_0LA1RG_0RF1LD_1LE0LB_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=0111 d1=0101 d1a=01 *)
Lemma sbc7_13914_12 : ~halts (TM_from_str "1RB0LE_0RC0RD_1LD1RA_0LA1RG_0RF1LD_1LE1LD_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat E A D [0] [1] [0;1] [1] [0;1;1;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_13914_13 : ~halts (TM_from_str "1RB0LE_0RC0RD_1LD1RA_0LA1RG_0RF1LD_1LG---_0RE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat A C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1101 d1=1111 d1a=11 *)
Lemma sbc7_13914_14 : ~halts (TM_from_str "1RB0LE_0RC0RD_1LD1RA_0LA1RG_1LF0LB_1RC1RF_---0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D A [0] [0] [0;1] [0] [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1] [1;0;1] 15000%N. Qed.
