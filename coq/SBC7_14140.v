(* SBC7_14140.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14140) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_14140_00 : ~halts (TM_from_str "1RB0LF_0LC1RD_1RB0RD_1RE---_1LA0RC_1LG0RD_0RG0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B E [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_14140_01 : ~halts (TM_from_str "1RB0LF_0LC1RD_1RB1LA_0RE---_1LF0RC_1LG0RC_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC1LD_1LB1RA_0LE---_1RF0LC_1RG0LC_0RC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E G C [0] [1] [1;1;0] [1] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_14140_02 : ~halts (TM_from_str "1RB0LF_0LC1RD_1RF0RD_0RE---_1LB1RA_0LG0LG_0RE1LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_14140_03 : ~halts (TM_from_str "1RB0LF_0LC1RD_1RF0RD_0RE---_1LB1RA_0LG1LB_0RE1LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14140_04 : ~halts (TM_from_str "1RB0LF_0LC1RE_0LA0RD_1RE1LB_1LA0RD_1LG---_1RD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC1LE_0RA0LD_1LE1RB_1RA0LD_1RG---_1LD0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D G A [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14140_05 : ~halts (TM_from_str "1RB0LF_0LC1RE_0LD1LC_1RA1RE_0RA0RG_1LC---_1RD0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14140_06 : ~halts (TM_from_str "1RB0LF_0LC1RE_0LD1LC_1RA1RE_0RA0RG_1RB---_1RD0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14140_07 : ~halts (TM_from_str "1RB0LF_0LC1RE_0LD1LC_1RA1RE_0RA0RG_1RB---_1RE0RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14140_08 : ~halts (TM_from_str "1RB0LF_0LC1RE_0RA0LD_1LA0RG_1RD---_1LA1RD_1RD1RC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F D C [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14140_09 : ~halts (TM_from_str "1RB0LF_0LC1RE_0RA0LD_1LA0RG_1RD---_1LA1RF_1RD1RC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F D C [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_14140_10 : ~halts (TM_from_str "1RB0LF_0LC1RE_0RA0LD_1LA0RG_1RF---_1LA1RD_1RF1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F F G [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14140_11 : ~halts (TM_from_str "1RB0LF_0LC1RE_0RD1LB_0LE0RF_1RF0LA_0RG---_1LB1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14140_12 : ~halts (TM_from_str "1RB0LF_0LC1RE_0RD1RC_1LE1RA_0LA0RG_0RB1LF_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14140_13 : ~halts (TM_from_str "1RB0LF_0LC1RE_1LA0LD_0RB0RE_1RD1LG_1LA1RC_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F D C [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14140_14 : ~halts (TM_from_str "1RB0LF_0LC1RE_1LA0LD_0RB0RG_1RD---_1LA1RC_1RD1RC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F D C [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.
