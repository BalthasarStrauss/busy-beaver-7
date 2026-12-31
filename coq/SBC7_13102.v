(* SBC7_13102.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13102) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13102_00 : ~halts (TM_from_str "1RB---_1RC1RE_0LD1LC_1RA1RE_0RF0RG_1LC0LF_1RB0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_13102_01 : ~halts (TM_from_str "1RB---_1RC1RE_1LD0RF_1LG0LB_0LF0RG_0RA0LC_1RB1LB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C B A [0] [1] [0;1;0] [1] [0;0;0;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] [0;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=111101 d1=111111 d1a=- *)
Lemma sbc7_13102_02 : ~halts (TM_from_str "1RB---_1RC1RF_1LD0RG_1LB0LE_1LD1LF_0LG0RD_1RF1RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E C B [0] [1] [1;0;0] [1] [1;1;1;1;0;1] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0010 d1a=- *)
Lemma sbc7_13102_03 : ~halts (TM_from_str "1RB---_1RC1RG_0LD0RC_0RA0LE_1LF0RF_1LC1RD_0LE1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C F [1] [0] [0] [0] [0;1;1;0] [0;0;1;0] [0;0;1;1] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=111 d1=101 d1a=- *)
Lemma sbc7_13102_04 : ~halts (TM_from_str "1RB---_1RC1RG_0RD0LB_1RE0LF_1LD0RA_1LB0LE_1RA0LD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F C B [0] [1] [0] [1] [1;1;1] [1;0;1] [1;0;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_13102_05 : ~halts (TM_from_str "1RB---_1RC1RG_1LD0RD_1RB0LE_1LD0LF_0RG1RF_1RC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_13102_06 : ~halts (TM_from_str "1RB---_1RC1RG_1LD0RE_1LF0LE_0RA0LC_1RB1RC_0LE0RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C B A [0] [1] [0;1;0] [1] [0;0;0;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] [0;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13102_07 : ~halts (TM_from_str "1RB---_1RC1RG_1LD0RG_1LF0LE_1LD0RC_1LA1RD_1RC1RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F E G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13102_08 : ~halts (TM_from_str "1RB0LA_0LB1LC_1RD0LA_1RE0RD_1LA0RF_1RG---_1RC1LD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A E G [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13102_09 : ~halts (TM_from_str "1RB0LA_0LB1LC_1RD0RF_1LA0RE_1RC0RG_0RD0LC_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13102_10 : ~halts (TM_from_str "1RB0LA_0LC---_0LD1LC_1RE1RG_1RF0RD_1RC1RG_0RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_13102_11 : ~halts (TM_from_str "1RB0LA_0LC0LG_1RD1LB_1RE---_1LA0RF_0RB0LG_0RF0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC0RG_1LD1RB_1LE---_1RA0LF_0LB0RG_0LF0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E A G [1] [0] [1;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_13102_12 : ~halts (TM_from_str "1RB0LA_0LC0RA_0LD1LB_1RE1RA_0RF---_0RG0RE_1LB1RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B D E [1] [1] [0;0;1] [1] [0;0;0;0;1;1] [0;0;1;0;1;1] [0;0;1;0;0;1] [0;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13102_13 : ~halts (TM_from_str "1RB0LA_0LC0RA_1RF0RD_0LE---_1LB1RC_0RE0LG_0RF0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13102_14 : ~halts (TM_from_str "1RB0LA_0LC0RD_1LA0RB_1RE1LG_1LF0RF_1RD0LA_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E D [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.
