(* SBC7_20029.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20029) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_20029_00 : ~halts (TM_from_str "1RB1RA_1RC0RD_1LD1RG_0LA0LE_0LE0RF_0LC---_0RB0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D D G [1] [0] [0;1] [0] [0;1;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_20029_01 : ~halts (TM_from_str "1RB1RA_1RC0RD_1LD1RG_0LA0RE_---1LF_0LF1LD_0RB0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D D G [1] [0] [0;1] [0] [0;1;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=1 *)
Lemma sbc7_20029_02 : ~halts (TM_from_str "1RB1RA_1RC0RD_1LD1RG_0LA0RE_---1LF_0LF1LD_0RB0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C B [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_20029_03 : ~halts (TM_from_str "1RB1RA_1RC0RD_1RD0RG_1LE0RB_1RE0LF_0LA1LE_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C D [0] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_20029_04 : ~halts (TM_from_str "1RB1RA_1RC0RD_1RD1RG_1LE0RB_1RE0LF_0LA1LE_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C D [0] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_20029_05 : ~halts (TM_from_str "1RB1RA_1RC0RF_1LC0LD_1RA0LE_1LD1RE_1RB0RG_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E F B [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_20029_06 : ~halts (TM_from_str "1RB1RA_1RC0RF_1LD1LA_0LF0LE_0LC0LF_0RA1LG_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1LC0LF_1RD1RA_0RF0RE_0RC0RF_0LA1RG_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [1] [0] [1] [0] [0;1;0;0] [1;1;0;0] [1;1;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_20029_07 : ~halts (TM_from_str "1RB1RA_1RC0RF_1LD1LA_1RB0LE_0LC0LF_0RA1LG_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1LC0LF_1RD1RA_1LB0RE_0RC0RF_0LA1RG_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [1] [0] [1] [0] [0;1;0;0] [1;1;0;0] [1;1;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_20029_08 : ~halts (TM_from_str "1RB1RA_1RC0RF_1LD1LA_1RB0LE_0LC0LF_0RD1LG_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1LC0LF_1RD1RA_1LB0RE_0RC0RF_0LD1RG_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [1] [0] [1] [0] [0;1;0;0] [1;1;0;0] [1;1;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=1 *)
Lemma sbc7_20029_09 : ~halts (TM_from_str "1RB1RA_1RC0RF_1LD1RD_0RB0LE_0LE1LF_0LA0RG_---1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=1 *)
Lemma sbc7_20029_10 : ~halts (TM_from_str "1RB1RA_1RC0RF_1LD1RD_0RB0LE_0LE1LF_0LA1RG_---1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=1 *)
Lemma sbc7_20029_11 : ~halts (TM_from_str "1RB1RA_1RC0RF_1LD1RD_0RB0LE_1LG1LF_0LA0LE_---1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=1 *)
Lemma sbc7_20029_12 : ~halts (TM_from_str "1RB1RA_1RC0RF_1LD1RD_0RB0LE_1LG1LF_0LA0LE_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0000 d1=0001 d1a=01 *)
Lemma sbc7_20029_13 : ~halts (TM_from_str "1RB1RA_1RC0RF_1LD1RG_0LF0LE_1LC0LD_0RB---_1LA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1LC0LF_1RD1LG_0RF0RE_1RC0RD_0LB---_1RA0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G D E [1] [0] [1] [0] [0;0;0;0] [0;0;0;1] [1;1;1;1] [0;1] [0;0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0000 d1=0001 d1a=01 *)
Lemma sbc7_20029_14 : ~halts (TM_from_str "1RB1RA_1RC0RF_1LD1RG_0LF0LE_1LC0LD_0RB---_1RA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1LC0LF_1RD1LG_0RF0RE_1RC0RD_0LB---_1LA0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G D E [1] [0] [1] [0] [0;0;0;0] [0;0;0;1] [1;1;1;1] [0;1] [0;0;0;0] 15000%N. Qed.
