(* SBC7_19372.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19372) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_19372_00 : ~halts (TM_from_str "1RB1LB_0RC1RG_1LD1RE_0LA0LF_1RF0LD_0RC0RB_---1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B B E [1] [0] [0;1] [0] [1;1;0;0] [1;1;0;1] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_19372_01 : ~halts (TM_from_str "1RB1LB_0RC1RG_1LD1RE_0LA1LD_1RF0LD_0RC0RB_---1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B B E [1] [0] [0;1] [0] [1;1;0;0] [1;1;0;1] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=011111 d1=111111 d1a=111 *)
Lemma sbc7_19372_02 : ~halts (TM_from_str "1RB1LB_1LA1LC_1LG0RD_0RG1RE_---1RF_0RA0RD_0LA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RA1RC_1RG0LD_0LG1LE_---1LF_0LA0LD_0RA1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F B G [1] [1] [1;0;1] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [1;0;1;1;0;1] [1;1;1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=011111 d1=111111 d1a=111 *)
Lemma sbc7_19372_03 : ~halts (TM_from_str "1RB1LB_1LA1LC_1RG0RD_0RG1RE_---1RF_0RA0RD_0LA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RA1RC_1LG0LD_0LG1LE_---1LF_0LA0LD_0RA1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F B G [1] [1] [1;0;1] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [1;0;1;1;0;1] [1;1;1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_19372_04 : ~halts (TM_from_str "1RB1LB_1LB0LC_0LD0LA_1RE0LA_0RF---_1RG0RE_1LB1RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D F E [0] [0] [0;1;0] [0] [0;0;1;1;1;0] [1;0;1;1;1;0] [0;1;0;0;1;0] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_19372_05 : ~halts (TM_from_str "1RB1LB_1LB0LC_0LD1LG_1RE0LA_0RF---_1RG0RE_1LB1RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D F E [0] [0] [0;1;0] [0] [0;0;1;1;1;0] [1;0;1;1;1;0] [0;1;0;0;1;0] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=000111 d1=010111 d1a=01 *)
Lemma sbc7_19372_06 : ~halts (TM_from_str "1RB1LB_1LB0LC_0LD1RC_1RE0LA_0RF---_1RG0RE_1LB1RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C G F [0] [1] [1;0;0] [1] [0;0;0;1;1;1] [0;1;0;1;1;1] [1;0;0;1;0;0] [0;1] [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=10001 d1=10101 d1a=101 *)
Lemma sbc7_19372_07 : ~halts (TM_from_str "1RB1LB_1LB0RC_---0RD_1RE0LF_1LD1RA_1LE0LG_1LB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RB0LC_---0LD_1LE0RF_1RD1LA_1RE0RG_1RB0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D B [0] [1] [1] [1] [1;0;0;0;1] [1;0;1;0;1] [1;1;1;0;0] [1;0;1] [1;1;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=101011 d1=101101 d1a=- *)
Lemma sbc7_19372_08 : ~halts (TM_from_str "1RB1LB_1LC---_0RD0LB_1RE1LE_1LF0RG_0LG0LA_1RF0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC---_0LD0RB_1LE1RE_1RF0LG_0RG0RA_1LF0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G F C [0] [1] [1;0;0] [1] [1;0;1;0;1;1] [1;0;1;1;0;1] [1;0;0;1;0;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=011101 d1=101101 d1a=- *)
Lemma sbc7_19372_09 : ~halts (TM_from_str "1RB1LB_1LC---_1LD0LB_0LE0LA_1RD0RF_1RG0LC_1LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC---_1RD0RB_0RE0RA_1LD0LF_1LG0RC_1RC0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E C D [0] [1] [1;0;0] [1] [0;1;1;1;0;1] [1;0;1;1;0;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=010111 d1=011011 d1a=- *)
Lemma sbc7_19372_10 : ~halts (TM_from_str "1RB1LB_1LC---_1LD0LB_0LE0LA_1RD0RF_1RG0LG_0RB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC---_1RD0RB_0RE0RA_1LD0LF_1LG0RG_0LB0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F C B [0] [1] [0;1;0] [1] [0;1;0;1;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] (@nil Sym) [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_19372_11 : ~halts (TM_from_str "1RB1LB_1LC---_1RE0LD_1LE1RG_1RF0RA_1RD0RF_0RC0RE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E F E [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_19372_12 : ~halts (TM_from_str "1RB1LB_1LC0LA_---1LD_1RE1RB_0LC1RF_0RG1RE_0LA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B F D [1] [1] [0;1] [1] [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19372_13 : ~halts (TM_from_str "1RB1LB_1LC0LA_1RD0RA_0RF1RE_1RD0RD_1RG1LA_1LF---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19372_14 : ~halts (TM_from_str "1RB1LB_1LC0LA_1RD0RA_1RF1RE_1RD0RD_1RG0LA_1LB---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.
