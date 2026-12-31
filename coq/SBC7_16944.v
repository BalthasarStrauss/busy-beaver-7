(* SBC7_16944.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16944) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16944_00 : ~halts (TM_from_str "1RB1RE_0RC---_1LD1LG_0LA1LD_0RF0RG_1LD0LF_1RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16944_01 : ~halts (TM_from_str "1RB1RE_0RC---_1LD1LG_0LA1LD_0RF0RG_1LE0LC_1RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_16944_02 : ~halts (TM_from_str "1RB1RE_0RC---_1LD1LG_0LA1LD_0RF0RG_1RA0LC_1RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G E [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16944_03 : ~halts (TM_from_str "1RB1RE_0RC---_1LD1LG_0LA1LD_0RF0RG_1RB0LC_1RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16944_04 : ~halts (TM_from_str "1RB1RE_0RC---_1LD1LG_0LA1LD_0RF0RG_1RC0LC_1RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16944_05 : ~halts (TM_from_str "1RB1RE_0RC---_1LD1LG_0LA1LD_1RF0RG_0LD0LD_1RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16944_06 : ~halts (TM_from_str "1RB1RE_0RC---_1LD1LG_0LA1LD_1RF0RG_0LE0LD_1RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16944_07 : ~halts (TM_from_str "1RB1RE_0RC---_1LD1LG_0LA1LD_1RF0RG_0LF0LD_1RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16944_08 : ~halts (TM_from_str "1RB1RE_0RC---_1LD1LG_0LA1LD_1RF0RG_0LG0LD_1RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16944_09 : ~halts (TM_from_str "1RB1RE_0RC---_1LD1LG_0LE1RG_0RF1LD_0LA0RB_0RA0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_16944_10 : ~halts (TM_from_str "1RB1RE_0RC---_1LD1RA_0LE0LD_1RB0LF_1RE0LG_1RC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC---_1RD1LA_0RE0RD_1LB0RF_1LE0RG_1LC0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C E D [0] [0] [1;1;0] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16944_11 : ~halts (TM_from_str "1RB1RE_0RC---_1LD1RF_0LA0LC_0LF0RD_0RG1LE_0LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16944_12 : ~halts (TM_from_str "1RB1RE_0RC---_1LD1RF_0LA0LE_0LF1RD_0RG1LE_0LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F B [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16944_13 : ~halts (TM_from_str "1RB1RE_0RC---_1LD1RF_0LA0RB_0LF---_0RD0LG_0RC0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16944_14 : ~halts (TM_from_str "1RB1RE_0RC---_1LD1RF_0LA0RB_0LF---_0RD0LG_0RC1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
