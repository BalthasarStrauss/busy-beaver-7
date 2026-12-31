(* SBC7_13044.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13044) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13044_00 : ~halts (TM_from_str "1RB0LA_0LC0RA_1RF0RD_0LE0RF_1LB1RC_0RE1LG_---1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=000101 d1=010101 d1a=01 *)
Lemma sbc7_13044_01 : ~halts (TM_from_str "1RB0LA_0LC0RD_1RA1LA_1RE0RG_1LA0RF_1RD1RC_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat A E D [0] [1] [1;0;1;0] [1] [0;0;0;1;0;1] [0;1;0;1;0;1] [1;0;1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13044_02 : ~halts (TM_from_str "1RB0LA_0LC0RD_1RD1LA_1RE---_1LF0RG_1RG1RC_0RB0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13044_03 : ~halts (TM_from_str "1RB0LA_0LC0RD_1RD1LA_1RE0LA_1LA0RF_0RB1RG_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13044_04 : ~halts (TM_from_str "1RB0LA_0LC0RD_1RD1LA_1RE0LA_1LD0RF_0RB0RG_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13044_05 : ~halts (TM_from_str "1RB0LA_0LC0RD_1RD1LA_1RE1RF_0LD0RG_1LA---_0RB1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13044_06 : ~halts (TM_from_str "1RB0LA_0LC0RD_1RF1LA_1RE0LB_1RC0RG_1LA0RB_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13044_07 : ~halts (TM_from_str "1RB0LA_0LC0RE_1RE1RD_0LD1LA_1RF---_1LG0RG_0RB0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13044_08 : ~halts (TM_from_str "1RB0LA_0LC0RF_0RE1LD_0LC0RA_1LA0RG_1LD1RC_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_13044_09 : ~halts (TM_from_str "1RB0LA_0LC0RF_1LE1LD_1LB0LF_1LF---_1RG1RB_1LA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC0LF_1RE1RD_1RB0RF_1RF---_1LG1LB_1RA1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G A F [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13044_10 : ~halts (TM_from_str "1RB0LA_0LC0RF_1RF0RD_0LE---_1LA0RG_1RE---_0RB0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13044_11 : ~halts (TM_from_str "1RB0LA_0LC0RG_1RG1RD_1LE1RF_0RA0LF_0RB0LA_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_13044_12 : ~halts (TM_from_str "1RB0LA_0LC1RB_0RD0LD_1LE0RB_1LF---_1LA0RG_1RA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC1LB_0LD0RD_1RE0LB_1RF---_1RA0LG_1LA1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A A F [1] [0] [0;1] [0] [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_13044_13 : ~halts (TM_from_str "1RB0LA_0RC---_0LD1RG_0RE1LF_1LF0RB_0LG0RA_1RE0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G B [0] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13044_14 : ~halts (TM_from_str "1RB0LA_0RC---_1LD1RG_1LE0RB_0RA1RF_0RC0LF_0RD0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C D [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
