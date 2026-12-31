(* SBC7_16908.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16908) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_16908_00 : ~halts (TM_from_str "1RB1RD_1RC1RG_1LA0RF_0LE1LD_1LB0LC_1RA---_1RD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC1LG_1RA0LF_0RE1RD_1RB0RC_1LA---_1LD0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B E A [1] [0] [1;0] [0] [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_16908_01 : ~halts (TM_from_str "1RB1RD_1RC1RG_1LA0RF_0LE1LD_1LB0LC_1RA---_1RE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC1LG_1RA0LF_0RE1RD_1RB0RC_1LA---_1LE0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B E A [1] [0] [1;0] [0] [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_16908_02 : ~halts (TM_from_str "1RB1RD_1RC1RG_1LA0RF_0LE1LD_1RF---_1LC0RG_0RB0LF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A G F [1] [1] [1;0;1] [1] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_16908_03 : ~halts (TM_from_str "1RB1RD_1RC1RG_1LA0RF_1LE1LD_0RF---_1LC0RG_0RB0LF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A G F [1] [1] [1;0;1] [1] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_16908_04 : ~halts (TM_from_str "1RB1RD_1RC1RG_1LD1RD_0RB0LE_1LA0LF_1RA1RC_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_16908_05 : ~halts (TM_from_str "1RB1RD_1RC1RG_1RD1LF_1LE0RC_---0LA_0RB0LE_1RF0LD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A C D [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16908_06 : ~halts (TM_from_str "1RB1RE_0LB0LC_0RD1RE_1LA0RG_0RF0LE_1LD1RC_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F D [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1000 d1a=- *)
Lemma sbc7_16908_07 : ~halts (TM_from_str "1RB1RE_0LB0LC_1LD0LD_0RA1LE_0RF0LF_1RD1LG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RB0RC_1RD0RD_0LA1RE_0LF0RF_1LD1RG_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [1;1;0;0] [1;0;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16908_08 : ~halts (TM_from_str "1RB1RE_0LB0LC_1RA0LD_1LC1RD_1RF0RG_0RC0RE_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16908_09 : ~halts (TM_from_str "1RB1RE_0LB0LC_1RA0LD_1LC1RD_1RF1RG_0RC0RE_---0LF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16908_10 : ~halts (TM_from_str "1RB1RE_0LB0LC_1RD1LC_1RA1LB_0RA0RF_1RG0RA_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_16908_11 : ~halts (TM_from_str "1RB1RE_0LB0RC_0LD1RG_1RE0LE_0RF1LC_1LC1RA_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16908_12 : ~halts (TM_from_str "1RB1RE_0LB0RC_1LD0RD_1LA0RE_1LA0LF_0LG1LC_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RB0LC_1RD0LD_1RA0LE_1RA0RF_0RG1RC_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16908_13 : ~halts (TM_from_str "1RB1RE_0LB0RC_1LD0RD_1LA0RG_0LG0LF_---1LC_1LA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RB0LC_1RD0LD_1RA0LG_0RG0RF_---1RC_1RA0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16908_14 : ~halts (TM_from_str "1RB1RE_0LB0RC_1LD1RE_1LA0RG_0RD0LF_0RC0LF_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
