(* SBC7_17086.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17086) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17086_00 : ~halts (TM_from_str "1RB1RE_1LC1LG_1LD1LD_0RE---_1RF0RA_1LB0LA_1LB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1RG_1RD1RD_0LE---_1LF0LA_1RB0RA_1RB0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F G B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_17086_01 : ~halts (TM_from_str "1RB1RE_1LC1LG_1RA0LD_1LB0RF_0RA0LF_0LA0RE_---1RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C E F [1] [1] [1;0;1] [1] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_17086_02 : ~halts (TM_from_str "1RB1RE_1LC1RA_1LD1LC_1LE---_0LF0LG_1RG0RA_0LB1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LA_1RD1RC_1RE---_0RF0RG_1LG0LA_0RB1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B G C [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17086_03 : ~halts (TM_from_str "1RB1RE_1LC1RA_1RD0LC_0RE1LA_0LB1RF_0RG---_0LA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17086_04 : ~halts (TM_from_str "1RB1RE_1LC1RA_1RD0LC_0RE1LA_0LB1RF_0RG---_0LE0RD") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat C E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17086_05 : ~halts (TM_from_str "1RB1RE_1LC1RB_1RA0LD_1LC0LB_1RF---_1RG0LG_0RC0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B F E [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_17086_06 : ~halts (TM_from_str "1RB1RE_1LC1RC_0RG0LD_0LE1LA_1RF1LC_0RD---_1RB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C A [1] [1] [0;1] [1] [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001101 d1=011101 d1a=01 *)
Lemma sbc7_17086_07 : ~halts (TM_from_str "1RB1RE_1LC1RC_1LD0LB_1RE0LF_1LE0RA_0LB0LG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LC_1RD0RB_1LE0RF_1RE0LA_0RB0RG_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A C D [0] [1] [1;0;0] [1] [0;0;1;1;0;1] [0;1;1;1;0;1] [1;0;0;1;0;0] [0;1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_17086_08 : ~halts (TM_from_str "1RB1RE_1LC1RD_0LA0LD_1LE0RF_1RD0LB_1RG0LA_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LD_0RA0RD_1RE0LF_1LD0RB_1LG0RA_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A C E [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17086_09 : ~halts (TM_from_str "1RB1RE_1LC1RD_0LD0LD_0RE0LA_0LF0RG_1RG0LA_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17086_10 : ~halts (TM_from_str "1RB1RE_1LC1RD_0LD0LD_0RE0LA_0LF0RG_1RG0LG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17086_11 : ~halts (TM_from_str "1RB1RE_1LC1RD_0LD0LD_0RE0LA_0LF0RG_1RG1RC_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17086_12 : ~halts (TM_from_str "1RB1RE_1LC1RD_0LD0LD_0RE1RE_0LF0RG_1RG0LA_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001111 d1=111111 d1a=11 *)
Lemma sbc7_17086_13 : ~halts (TM_from_str "1RB1RE_1LC1RD_0LD0LD_1LE0LF_1RA0RE_0LG1LC_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D A B [0] [1] [1;0;0] [1] [0;0;1;1;1;1] [1;1;1;1;1;1] [1;0;0;1;0;0] [1;1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001111 d1=111111 d1a=11 *)
Lemma sbc7_17086_14 : ~halts (TM_from_str "1RB1RE_1LC1RD_0LD0LD_1LE0LF_1RA0RE_1LG1LC_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D A B [0] [1] [1;0;0] [1] [0;0;1;1;1;1] [1;1;1;1;1;1] [1;0;0;1;0;0] [1;1] [1;1;1;1] 15000%N. Qed.
