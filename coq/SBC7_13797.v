(* SBC7_13797.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13797) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13797_00 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LA---_1LA1RD_1RF1RG_0RA0RE_0LG0LF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13797_01 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LA---_1LA1RD_1RF1RG_0RA0RE_1LD0LF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13797_02 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LA---_1LA1RD_1RF1RG_0RA0RE_1RC0LF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13797_03 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LA---_1LA1RD_1RF1RG_0RA0RE_1RD0LF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_13797_04 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LA0LE_0RE0LC_1LB1RF_1RG---_1LA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F D [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13797_05 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LA0RC_1LF0RB_0LA1LA_1LB0LG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LE_1RA0LC_1RF0LB_0RA1RA_1RB0RG_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_13797_06 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LA0RE_1LA1RC_1RD1RF_0RG0LC_---0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D D E [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_13797_07 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LA0RE_1LA1RC_1RD1RF_0RG0LC_---0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D D E [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_13797_08 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LA0RE_1LA1RC_1RD1RF_1RG0LC_---0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D D E [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_13797_09 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LA0RF_---0RA_1LC1RC_0LB1LG_0LG1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LE_1RA0LF_---0LA_1RC1LC_0RB1RG_0RG1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E G C [1] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_13797_10 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LA0RF_1LA1RC_1RD---_1RD1RG_0RA0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D D F [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_13797_11 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LA0RG_---1LA_0RE1LF_0LA0RF_0RF1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G F [1] [0] [0;1] [0] [1;1;0;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_13797_12 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LA0RG_---1LA_0RE1LF_0LA1RB_0RF1LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G B [1] [0] [0;1] [0] [1;1;0;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=100100 d1=100101 d1a=101 *)
Lemma sbc7_13797_13 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LA0RG_1LG0LC_0RF---_1RD0RA_0LC0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LE_1RA0LG_1RG0RC_0LF---_1LD0LA_0RC0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F D A [0] [0] [1] [0] [1;0;0;1;0;0] [1;0;0;1;0;1] [1;1;1;1;1;1] [1;0;1] [1;0;0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=100100 d1=100101 d1a=101 *)
Lemma sbc7_13797_14 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LA1LA_1LG0LC_0RF---_0RD0RA_0LC0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LE_1RA1RA_1RG0RC_0LF---_0LD0LA_0RC0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F D A [0] [0] [1] [0] [1;0;0;1;0;0] [1;0;0;1;0;1] [1;1;1;1;1;1] [1;0;1] [1;0;0;1;0;0] 15000%N. Qed.
