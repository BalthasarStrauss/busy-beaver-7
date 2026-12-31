(* SBC7_15658.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15658) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_15658_00 : ~halts (TM_from_str "1RB1LC_1RC0RF_1RD0LE_0LC1RA_0RA1LE_1RB1RG_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E F B [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_15658_01 : ~halts (TM_from_str "1RB1LC_1RC0RF_1RD0LE_0LC1RA_1RD1LE_1RB0RG_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E F B [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_15658_02 : ~halts (TM_from_str "1RB1LC_1RC0RF_1RD0LE_0LC1RA_1RD1LE_1RB1RG_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E F B [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=0 qR=0 d0=1000 d1=1110 d1a=111 *)
Lemma sbc7_15658_03 : ~halts (TM_from_str "1RB1LC_1RC0RG_0LA1RD_0RE1LD_1RB0RF_0RC0LB_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat A E C [0] [0] [1;0] [0] [1;0;0;0] [1;1;1;0] [1;0;1;0] [1;1;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=1 d0=0001 d1=1101 d1a=11 *)
Lemma sbc7_15658_04 : ~halts (TM_from_str "1RB1LC_1RC0RG_0LA1RD_0RE1LD_1RB0RF_0RC0LB_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat C D F [1] [1] [0;1] [1] [0;0;0;1] [1;1;0;1] [0;1;0;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15658_05 : ~halts (TM_from_str "1RB1LC_1RC0RG_0LD---_1RA1LE_1RF1LE_0LD0RA_0RF0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_15658_06 : ~halts (TM_from_str "1RB1LC_1RC0RG_0LD---_1RA1LE_1RF1LE_0LD0RA_0RF0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G A [1] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_15658_07 : ~halts (TM_from_str "1RB1LC_1RC0RG_0LD0RC_1LA0RE_1RF0LG_0RG0LA_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC0LG_0RD0LC_1RA0LE_1LF0RG_0LG0RA_1LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G A D [0] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15658_08 : ~halts (TM_from_str "1RB1LC_1RC0RG_0LD0RF_1RA1LE_1RF1LE_---0RA_1RA0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=1101 d1=1111 d1a=1 *)
Lemma sbc7_15658_09 : ~halts (TM_from_str "1RB1LC_1RC0RG_0RD0LF_1RE1RA_1LA1RA_0LA1LD_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D G A [1] [0] [0;1] [0] [1;1;0;1] [1;1;1;1] [0;1;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_15658_10 : ~halts (TM_from_str "1RB1LC_1RC0RG_0RD0LF_1RE1RA_1LC1RA_0LA1LD_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F B D [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_15658_11 : ~halts (TM_from_str "1RB1LC_1RC0RG_0RD0LF_1RE1RA_1LD1RA_0LA1LD_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F B D [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_15658_12 : ~halts (TM_from_str "1RB1LC_1RC0RG_0RD0LF_1RE1RA_1LE1RA_0LA1LD_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F B D [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15658_13 : ~halts (TM_from_str "1RB1LC_1RC0RG_0RD1RF_0RE0LD_0LF0RG_1LA0RD_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F E [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15658_14 : ~halts (TM_from_str "1RB1LC_1RC0RG_0RD1RF_0RE0LF_0LF0RG_1LA0RD_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
