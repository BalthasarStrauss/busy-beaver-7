(* SBC7_17064.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17064) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_17064_00 : ~halts (TM_from_str "1RB1RE_1LB0LC_1RD0LE_1LA0RG_0RF0LA_0LA1RC_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C G [0] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_17064_01 : ~halts (TM_from_str "1RB1RE_1LB0LC_1RD0LG_0LA0RE_0RF---_0LA1RC_0RD0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F D [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_17064_02 : ~halts (TM_from_str "1RB1RE_1LB0LC_1RD0LG_0LA0RE_0RF---_0LA1RC_0RF0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F D [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_17064_03 : ~halts (TM_from_str "1RB1RE_1LB0LC_1RD0LG_0LA0RE_0RF---_0LG1RC_0RD0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F D [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17064_04 : ~halts (TM_from_str "1RB1RE_1LB0LC_1RD0RE_1LC1RG_0LB1LF_1LC---_1RA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C G D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17064_05 : ~halts (TM_from_str "1RB1RE_1LB0RC_1LD0RD_1LA0RG_0LG0LF_---1LC_1LA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RB0LC_1RD0LD_1RA0LG_0RG0RF_---1RC_1RA0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17064_06 : ~halts (TM_from_str "1RB1RE_1LB0RC_1LD1RC_1RA0LC_1RF1RG_0RD0RE_---0LF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=1111 d1a=1 *)
Lemma sbc7_17064_07 : ~halts (TM_from_str "1RB1RE_1LB1LC_1LD1LF_1RE1LE_1RF0RA_0RB1RG_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RB1RC_1RD1RF_1LE1RE_1LF0LA_0LB1LG_---0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F E [1] [1] [0;1] [1] [0;0;0;1] [1;1;1;1] [0;1;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=1101 d1=0101 d1a=01 *)
Lemma sbc7_17064_08 : ~halts (TM_from_str "1RB1RE_1LB1RC_0RD0RB_1LE1RA_0LF---_1RB0LG_0RD0LC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat G C A [0] [1] [0;1] [1] [1;1;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=000101 d1=100101 d1a=1 *)
Lemma sbc7_17064_09 : ~halts (TM_from_str "1RB1RE_1LB1RC_1RE1LD_0LF0LC_0RB0LA_---0LG_0LA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RB1LC_1LE1RD_0RF0RC_0LB0RA_---0RG_0RA0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B B F [0] [1] [1;1;0] [1] [0;0;0;1;0;1] [1;0;0;1;0;1] [1;1;0;1;1;0] [1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17064_10 : ~halts (TM_from_str "1RB1RE_1LC---_0LD1LC_1RD1RE_0RG0RF_1RE0RA_1RB0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17064_11 : ~halts (TM_from_str "1RB1RE_1LC---_0LD1LC_1RD1RE_1RG0RF_1RE0RA_0LF0LC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17064_12 : ~halts (TM_from_str "1RB1RE_1LC---_0LG1LD_0RA0LB_0RF1LE_1RG0RD_1RD0LD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat G A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17064_13 : ~halts (TM_from_str "1RB1RE_1LC---_0LG1LD_0RA0LB_0RF1LF_1RG0RD_1RD0LD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat G A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_17064_14 : ~halts (TM_from_str "1RB1RE_1LC---_0RD1LC_0LB1RA_1RF0LG_1RC0RF_1LF1LE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F F E [1] [0] [0;1] [0] [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.
