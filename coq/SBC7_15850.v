(* SBC7_15850.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15850) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15850_00 : ~halts (TM_from_str "1RB1LE_0LC0RF_0LF0RD_0RE0LB_1LC1LF_1RD1RG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0LF_0RF0LD_0LE0RB_1RC1RF_1LD1LG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_15850_01 : ~halts (TM_from_str "1RB1LE_0LC0RF_0RD1RC_1LE1RA_0LA0RG_0LG---_0RC0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_15850_02 : ~halts (TM_from_str "1RB1LE_0LC0RF_0RD1RC_1LE1RA_0LA1RF_0RD0LG_---0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15850_03 : ~halts (TM_from_str "1RB1LE_0LC0RF_0RE1RD_0RB0LG_1LC1LF_0LA1LD_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0LF_0LE1LD_0LB0RG_1RC1RF_0RA1RD_---0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B A C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15850_04 : ~halts (TM_from_str "1RB1LE_0LC0RF_0RE1RD_0RB0LG_1LF1LD_0LA1RD_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0LF_0LE1LD_0LB0RG_1RF1RD_0RA1LD_---0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat F E F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_15850_05 : ~halts (TM_from_str "1RB1LE_0LC0RF_1LA0LD_0RE0RF_0LC0LG_1RD0RB_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0LF_1RA0RD_0LE0LF_0RC0RG_1LD0LB_1RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D D E [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_15850_06 : ~halts (TM_from_str "1RB1LE_0LC0RF_1LA0LD_0RE0RF_0LC0LG_1RD0RE_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0LF_1RA0RD_0LE0LF_0RC0RG_1LD0LE_1RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D D E [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15850_07 : ~halts (TM_from_str "1RB1LE_0LC0RF_1LA0RD_1RC1LD_1LF---_1RC0LG_1LF1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0LF_1RA0LD_1LC1RD_1RF---_1LC0RG_1RF1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D F B [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_15850_08 : ~halts (TM_from_str "1RB1LE_0LC0RF_1LA0RD_1RC1LF_1LD---_1RC0LG_1LD1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0LF_1RA0LD_1LC1RF_1RD---_1LC0RG_1RD1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D D G [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15850_09 : ~halts (TM_from_str "1RB1LE_0LC0RF_1LA0RD_1RC1LF_1LF---_1RC0LG_1LF1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0LF_1RA0LD_1LC1RF_1RF---_1LC0RG_1RF1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D F B [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15850_10 : ~halts (TM_from_str "1RB1LE_0LC0RF_1LA1RD_0RB0LC_0RD1RG_1RG---_1LA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15850_11 : ~halts (TM_from_str "1RB1LE_0LC0RF_1LA1RD_0RB0LC_0RD1RG_1RG---_1LD0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15850_12 : ~halts (TM_from_str "1RB1LE_0LC0RF_1LA1RD_0RB0LD_0RD1RG_1RG---_1LA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_15850_13 : ~halts (TM_from_str "1RB1LE_0LC0RF_1LD1RD_0LE---_1RG0RF_1LB0RG_0RA0LF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A F [0] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15850_14 : ~halts (TM_from_str "1RB1LE_0LC0RF_1RD1LC_1LA0RC_1LF---_0LA0LG_1LF1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0LF_1LD1RC_1RA0LC_1RF---_0RA0RG_1RF1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C F B [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.
