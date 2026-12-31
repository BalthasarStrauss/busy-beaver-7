(* SBC7_15776.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15776) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_15776_00 : ~halts (TM_from_str "1RB1LD_1LC0RF_0LE0RA_0LC0RG_1LA0LC_1RD1LA_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LF_0RE0LA_0RC0LG_1RA0RC_1LD1RA_---0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B C D [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_15776_01 : ~halts (TM_from_str "1RB1LD_1LC0RF_0LE0RA_0LC0RG_1LA0LC_1RD1LA_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LF_0RE0LA_0RC0LG_1RA0RC_1LD1RA_---1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B C D [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_15776_02 : ~halts (TM_from_str "1RB1LD_1LC0RF_0LE0RA_0LC1RG_1LA0LC_1RD0RC_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LF_0RE0LA_0RC1LG_1RA0RC_1LD0LC_---1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B C D [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_15776_03 : ~halts (TM_from_str "1RB1LD_1LC0RF_0LE0RA_0LC1RG_1LA0LC_1RD0RC_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LF_0RE0LA_0RC1LG_1RA0RC_1LD0LC_---1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B C D [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_15776_04 : ~halts (TM_from_str "1RB1LD_1LC0RF_0LE0RA_0LC1RG_1LA0LC_1RD1LA_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LF_0RE0LA_0RC1LG_1RA0RC_1LD1RA_---1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B C D [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_15776_05 : ~halts (TM_from_str "1RB1LD_1LC0RF_0LE0RA_0LC1RG_1LA0LC_1RD1LD_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LF_0RE0LA_0RC1LG_1RA0RC_1LD1RD_---1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B C D [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15776_06 : ~halts (TM_from_str "1RB1LD_1LC0RF_0RA0LD_0RE1RC_0RB0LG_1RG---_1LA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15776_07 : ~halts (TM_from_str "1RB1LD_1LC0RF_0RA0LD_0RE1RG_0RB0LG_1RG---_1LA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_15776_08 : ~halts (TM_from_str "1RB1LD_1LC0RF_0RB0RA_0LE1LG_1LA1RC_1RE1LD_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D C F [1] [1] [1;0;1] [1] [1;0;0;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15776_09 : ~halts (TM_from_str "1RB1LD_1LC0RF_0RE0LD_0RE1RC_0RB0LG_1RG---_1LA0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15776_10 : ~halts (TM_from_str "1RB1LD_1LC0RF_0RE0LD_0RE1RC_0RB0LG_1RG---_1LA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15776_11 : ~halts (TM_from_str "1RB1LD_1LC0RF_0RE0LD_0RE1RC_0RB0LG_1RG---_1LA1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15776_12 : ~halts (TM_from_str "1RB1LD_1LC0RF_0RE0LD_0RE1RG_0RB0LG_1RG---_1LA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15776_13 : ~halts (TM_from_str "1RB1LD_1LC0RF_1LA1RC_0LE0LA_0LF1LG_0RC0LE_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LF_1RA1LC_0RE0RA_0RF1RG_0LC0RE_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C D A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15776_14 : ~halts (TM_from_str "1RB1LD_1LC0RF_1LA1RC_0LE0LA_0LF1LG_0RC0LE_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LF_1RA1LC_0RE0RA_0RF1RG_0LC0RE_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C D A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.
