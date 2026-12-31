(* SBC7_17292.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17292) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=111110 d1a=11 *)
Lemma sbc7_17292_00 : ~halts (TM_from_str "1RB1RG_1LB1LC_0LD1LF_1LE0LC_1RB0LA_0RA0RC_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RB1RC_0RD1RF_1RE0RC_1LB0RA_0LA0LC_---0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A D C [0] [0] [0;1;0] [0] [0;0;1;1;1;0] [1;1;1;1;1;0] [0;1;0;0;1;0] [1;1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=111110 d1a=11 *)
Lemma sbc7_17292_01 : ~halts (TM_from_str "1RB1RG_1LB1LC_0LD1LF_1LE0LC_1RB0LE_0RA0RC_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RB1RC_0RD1RF_1RE0RC_1LB0RE_0LA0LC_---0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A D C [0] [0] [0;1;0] [0] [0;0;1;1;1;0] [1;1;1;1;1;0] [0;1;0;0;1;0] [1;1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_17292_02 : ~halts (TM_from_str "1RB1RG_1LB1LC_1RD0LF_---0RE_1LF1RA_0LA0RC_0LD0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RB1RC_1LD0RF_---0LE_1RF1LA_0RA0LC_0RD0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A A F [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17292_03 : ~halts (TM_from_str "1RB1RG_1LB1RC_---0LD_0LD1LE_1LF0LD_1RA0RD_0RF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17292_04 : ~halts (TM_from_str "1RB1RG_1LB1RC_---0LD_0LF1LE_1LF0LB_1RA0RD_0RF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17292_05 : ~halts (TM_from_str "1RB1RG_1LB1RC_0LD1RC_1LF0LE_---1LD_1RA0RE_1RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F G A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17292_06 : ~halts (TM_from_str "1RB1RG_1LC---_---1RD_1LF0LE_0LE1LD_1RA0RE_0RF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17292_07 : ~halts (TM_from_str "1RB1RG_1LC---_0LB1RD_1LF0LE_0RC1LD_1RA0RE_0RF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17292_08 : ~halts (TM_from_str "1RB1RG_1LC---_0LB1RD_1LF0LE_1LC1LD_1RA0RE_0RF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17292_09 : ~halts (TM_from_str "1RB1RG_1LC---_0LE1RD_1LF0LE_1LC1LD_1RA0RE_0RF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_17292_10 : ~halts (TM_from_str "1RB1RG_1LC---_0RA0LD_1LE1LC_1RF1RD_1LC0RF_1RC0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F D [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17292_11 : ~halts (TM_from_str "1RB1RG_1LC---_0RD0LD_1RC1LE_1LF1RA_1RD0LF_0RA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F C D [0] [1] [0] [1] [0;1] [1;1] [0;0] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17292_12 : ~halts (TM_from_str "1RB1RG_1LC---_0RD1RD_1RA0RE_0LE1LF_1LD0LB_0RC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D G A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_17292_13 : ~halts (TM_from_str "1RB1RG_1LC---_0RE1LD_0LE1RG_1RF1LF_0RA0LC_1RC0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C G [1] [0] [0;1] [0] [1;1;0;0] [1;1;0;1] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17292_14 : ~halts (TM_from_str "1RB1RG_1LC---_1LD1RD_0RF0LE_1LF1RE_1RA0RG_1RC0LC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E C F [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.
