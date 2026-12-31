(* SBC7_15352.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15352) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15352_00 : ~halts (TM_from_str "1RB1LB_0RC0RF_1LD1RG_0LE0RB_1RB1LA_0LC---_0RD0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=100110 d1=110110 d1a=- *)
Lemma sbc7_15352_01 : ~halts (TM_from_str "1RB1LB_0RC0RF_1RD---_0LE0LE_1RA1LF_1LG1RA_1LD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0LF_1LD---_0RE0RE_1LA1RF_1RG1LA_1RD0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B E G [1] [0] [1;0;0] [0] [1;0;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] (@nil Sym) [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15352_02 : ~halts (TM_from_str "1RB1LB_0RC0RF_1RD0LE_0LA1RA_1LC1RE_1RB0RG_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15352_03 : ~halts (TM_from_str "1RB1LB_0RC0RF_1RD0LE_0LA1RA_1LC1RE_1RB1RG_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15352_04 : ~halts (TM_from_str "1RB1LB_0RC0RF_1RD0LE_0LA1RF_1LC1RE_1RB1RG_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_15352_05 : ~halts (TM_from_str "1RB1LB_0RC0RG_0LD---_1LE0LD_0LF0LF_1RA1LG_1LD1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0LG_0RD---_1RE0RD_0RF0RF_1LA1RG_1RD1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A D G [1] [0] [0;1;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;1;1;0;1;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_15352_06 : ~halts (TM_from_str "1RB1LB_0RC0RG_0LD0RA_1LE0LC_0LA0LF_1LG---_1LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0LG_0RD0LA_1RE0RC_0RA0RF_1RG---_1RD0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A D G [0] [0] [0;1;0] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_15352_07 : ~halts (TM_from_str "1RB1LB_0RC0RG_1LD1RA_0LE---_0LC1LF_0LA1LB_0RC0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15352_08 : ~halts (TM_from_str "1RB1LB_0RC0RG_1RD0LC_0LE---_1RG0LF_1LE0LF_1RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat F B A [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15352_09 : ~halts (TM_from_str "1RB1LB_0RC0RG_1RD0LD_0LE---_1RG0LF_1LE0LB_1RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15352_10 : ~halts (TM_from_str "1RB1LB_0RC0RG_1RD0LD_0LE---_1RG0LF_1LE0LF_1RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat F B A [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15352_11 : ~halts (TM_from_str "1RB1LB_0RC0RG_1RD0RE_0LA0RG_1LF---_0LD0RC_0RF0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C G [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_15352_12 : ~halts (TM_from_str "1RB1LB_0RC0RG_1RD1LF_0RE0RF_1LB1RC_0LC1RG_---0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_15352_13 : ~halts (TM_from_str "1RB1LB_0RC0RG_1RD1LF_0RE0RF_1LF1RC_0LC1RG_---0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=01100 d1=11100 d1a=1 *)
Lemma sbc7_15352_14 : ~halts (TM_from_str "1RB1LB_0RC0RG_1RD1RA_1LE0LC_0LF0LE_1LB1LD_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0LG_1LD1LA_1RE0RC_0RF0RE_1RB1RD_---1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E C [1] [0] [0;1] [0] [0;1;1;0;0] [1;1;1;0;0] [0;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.
