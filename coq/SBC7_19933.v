(* SBC7_19933.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19933) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_19933_00 : ~halts (TM_from_str "1RB1LF_1RC1RE_0RD0LG_1LE1RB_0LA---_0LG0RC_1LE0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [1] [1] [0;1] [1] [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1011 d1a=1 *)
Lemma sbc7_19933_01 : ~halts (TM_from_str "1RB1LF_1RC1RE_0RD1RC_1LE0RB_0LA---_1RF0LG_0RE1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G C D [0] [1] [1;0] [1] [0;0;1;1] [1;0;1;1] [1;0;1;0] [1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1011 d1a=1 *)
Lemma sbc7_19933_02 : ~halts (TM_from_str "1RB1LF_1RC1RE_0RD1RC_1LE0RB_0LA---_1RF0LG_1RB1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G C D [0] [1] [1;0] [1] [0;0;1;1] [1;0;1;1] [1;0;1;0] [1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1011 d1a=1 *)
Lemma sbc7_19933_03 : ~halts (TM_from_str "1RB1LF_1RC1RE_0RD1RC_1LE0RB_0LA0LG_1RE1LB_---1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B C D [1] [1] [1;0] [1] [0;0;1;1] [1;0;1;1] [1;0;1;0] [1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=0110 d1a=01 *)
Lemma sbc7_19933_04 : ~halts (TM_from_str "1RB1LF_1RC1RE_1LC0LD_0RF1LE_0RB0RD_0LG---_0LA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC1LE_1RC0RD_0LF1RE_0LB0LD_0RG---_0RA0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B A G [0] [0] [1;0] [0] [0;0;1;0] [0;1;1;0] [1;0;1;0] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_19933_05 : ~halts (TM_from_str "1RB1LF_1RC1RE_1LD0RA_0LF0LE_0LG0LC_1RF0RC_---1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C A [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_19933_06 : ~halts (TM_from_str "1RB1LF_1RC1RE_1LD0RA_0LF0LE_0RG0LC_1RF0RC_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C A [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_19933_07 : ~halts (TM_from_str "1RB1LF_1RC1RE_1LD0RA_0LF0LE_1LG0LC_1RF0RC_---0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C A [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_19933_08 : ~halts (TM_from_str "1RB1LF_1RC1RE_1RD0RB_1LC1RA_1LD---_1LC0LG_1LF0LA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A C B [0] [1] [0;1;0] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=111110 d1=111111 d1a=- *)
Lemma sbc7_19933_09 : ~halts (TM_from_str "1RB1LF_1RC1RE_1RD0RB_1LC1RA_1LD0LA_0LG0LE_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F B A [1] [0] [0;0;1] [0] [1;1;1;1;1;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=111110 d1=111111 d1a=- *)
Lemma sbc7_19933_10 : ~halts (TM_from_str "1RB1LF_1RC1RE_1RD0RB_1LC1RA_1LF---_0LB0LG_0LB0LA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F B A [1] [0] [0;0;1] [0] [1;1;1;1;1;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_19933_11 : ~halts (TM_from_str "1RB1LF_1RC1RE_1RD0RB_1LC1RA_1LF---_1LC0LG_1LF0LA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A C B [0] [1] [0;1;0] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_19933_12 : ~halts (TM_from_str "1RB1LF_1RC1RE_1RD0RB_1LC1RA_1LF0LA_0LG0LE_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A C B [0] [1] [0;1;0] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_19933_13 : ~halts (TM_from_str "1RB1LF_1RC1RE_1RD0RB_1LC1RA_1LF0LA_0LG0LE_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A C B [0] [1] [0;1;0] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_19933_14 : ~halts (TM_from_str "1RB1LF_1RC1RE_1RD0RB_1LC1RA_1LF0LA_1LG0LE_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A C B [0] [1] [0;1;0] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1] [1;1;1;1] 15000%N. Qed.
