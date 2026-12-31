(* SBC7_19282.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19282) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19282_00 : ~halts (TM_from_str "1RB0RG_1RC1RD_0LB0RA_1RE0LD_1LF1RC_1LD1RG_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E A [0] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19282_01 : ~halts (TM_from_str "1RB0RG_1RC1RD_0LB0RE_1RE0RA_1LF0LE_1RG1LE_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B A [1] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_19282_02 : ~halts (TM_from_str "1RB0RG_1RC1RD_0LD0LG_0RF1LE_1RG0LC_0LE---_0RA1RC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D A F [0] [0] [0;1;0] [0] [0;0;1;1;1;0] [1;0;1;1;1;0] [0;1;0;0;1;0] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_19282_03 : ~halts (TM_from_str "1RB0RG_1RC1RD_0LD0LG_1RF1LE_0LC0RD_0RA---_0RA0LG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D A F [0] [0] [0;1;0] [0] [0;0;1;1;1;0] [1;0;1;1;1;0] [0;1;0;0;1;0] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_19282_04 : ~halts (TM_from_str "1RB0RG_1RC1RD_0LD0LG_1RF1LE_1RD0LC_0RA---_0RA0LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D A F [0] [0] [0;1;0] [0] [0;0;1;1;1;0] [1;0;1;1;1;0] [0;1;0;0;1;0] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19282_05 : ~halts (TM_from_str "1RB0RG_1RC1RD_1LB0LF_1RD1RE_0RC0RA_0LD1LF_---1RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F E G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=0 d0=110100 d1=010100 d1a=01 *)
Lemma sbc7_19282_06 : ~halts (TM_from_str "1RB0RG_1RC1RD_1LB0RA_0RG0RE_1LC0LF_1LE0LF_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat C G B [1] [0] [1;0] [0] [1;1;0;1;0;0] [0;1;0;1;0;0] [1;0;1;0;1;0] [0;1] [1;0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19282_07 : ~halts (TM_from_str "1RB0RG_1RC1RD_1LB1RA_---0LE_1RG0LF_1LE1RF_1RC0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A C [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_19282_08 : ~halts (TM_from_str "1RB0RG_1RC1RD_1LD0RA_0RC1LE_0RE0LF_1LB1LE_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A D [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=110111 d1=111111 d1a=- *)
Lemma sbc7_19282_09 : ~halts (TM_from_str "1RB0RG_1RC1RD_1LD1LG_---1LE_1LF0RD_1LB0LC_1RA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC1LD_1RD1RG_---1RE_1RF0LD_1RB0RC_1LA1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A F C [1] [1] [0;1;1] [1] [1;1;0;1;1;1] [1;1;1;1;1;1] [0;1;1;0;1;1] (@nil Sym) [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=110111 d1=111111 d1a=- *)
Lemma sbc7_19282_10 : ~halts (TM_from_str "1RB0RG_1RC1RD_1LD1LG_---1LE_1LF1LF_1LB0LC_1RA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC1LD_1RD1RG_---1RE_1RF1RF_1RB0RC_1LA1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A F C [1] [1] [0;1;1] [1] [1;1;0;1;1;1] [1;1;1;1;1;1] [0;1;1;0;1;1] (@nil Sym) [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=110111 d1=111111 d1a=- *)
Lemma sbc7_19282_11 : ~halts (TM_from_str "1RB0RG_1RC1RD_1LD1LG_---1LE_1RD1LF_1LB0LC_1RA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC1LD_1RD1RG_---1RE_1LD1RF_1RB0RC_1LA1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A F C [1] [1] [0;1;1] [1] [1;1;0;1;1;1] [1;1;1;1;1;1] [0;1;1;0;1;1] (@nil Sym) [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19282_12 : ~halts (TM_from_str "1RB0RG_1RC1RD_1RD---_0RE0RA_0LF0LD_0LA0RG_1LE1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19282_13 : ~halts (TM_from_str "1RB0RG_1RC1RD_1RD---_0RE0RA_0LF0LE_0LA0RG_1LE1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19282_14 : ~halts (TM_from_str "1RB0RG_1RC1RD_1RD---_0RE0RA_0LF0LF_0LA0RG_1LE1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.
