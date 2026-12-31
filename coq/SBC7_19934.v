(* SBC7_19934.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19934) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_19934_00 : ~halts (TM_from_str "1RB1LF_1RC1RE_1RD0RB_1LC1RA_1LF0LA_1LG0LE_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A C B [0] [1] [0;1;0] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=011111 d1=111111 d1a=111 *)
Lemma sbc7_19934_01 : ~halts (TM_from_str "1RB1LF_1RC1RE_1RD0RB_1LC1RA_1LF0LG_---0LE_0LD1LD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G C B [0] [1] [0;1;0] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1;1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1011 d1a=1 *)
Lemma sbc7_19934_02 : ~halts (TM_from_str "1RB1LF_1RC1RF_0RD1RC_1LE0RB_0RA1LG_0LE---_1RG0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [1] [1;0] [1] [0;0;1;1] [1;0;1;1] [1;0;1;0] [1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_19934_03 : ~halts (TM_from_str "1RB1LF_1RC1RG_1LD0RA_0LF0LE_---0LC_1RF0RC_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C A [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_19934_04 : ~halts (TM_from_str "1RB1LF_1RC1RG_1LD0RA_0LF0LE_0LC0LC_1RF0RC_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C A [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_19934_05 : ~halts (TM_from_str "1RB1LF_1RC1RG_1LD0RA_0LF0LE_1LD0LE_1RF0RC_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C A [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_19934_06 : ~halts (TM_from_str "1RB1LF_1RC1RG_1LD0RA_0LF0LE_1LD0LE_1RF0RC_1LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C A [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_19934_07 : ~halts (TM_from_str "1RB1LF_1RC1RG_1LD0RA_0LF0LE_1LD0LE_1RF0RC_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C A [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_19934_08 : ~halts (TM_from_str "1RB1LF_1RC1RG_1LD0RA_1RC0LE_0LG1LF_0RF0LC_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B C [0] [1] [1;0] [1] [0;0;1;1] [0;1;1;1] [1;0;1;0] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_19934_09 : ~halts (TM_from_str "1RB1LF_1RC1RG_1LD0RA_1RC0LE_1LB1LF_0RF0LC_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A G [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_19934_10 : ~halts (TM_from_str "1RB1LF_1RC1RG_1LD0RA_1RC0LE_1LD1LF_0RD0LE_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [0] [1] [1;0] [1] [0;0;1;1] [0;1;1;1] [1;0;1;0] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_19934_11 : ~halts (TM_from_str "1RB1LF_1RC1RG_1LD0RA_1RC0LE_1LD1LF_0RF0LC_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B C [0] [1] [1;0] [1] [0;0;1;1] [0;1;1;1] [1;0;1;0] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_19934_12 : ~halts (TM_from_str "1RB1LF_1RC1RG_1LD0RA_1RC0LE_1LD1LF_0RF0LE_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [0] [1] [1;0] [1] [0;0;1;1] [0;1;1;1] [1;0;1;0] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_19934_13 : ~halts (TM_from_str "1RB1LF_1RC1RG_1RD0RB_0RE1RA_0LF---_1LC0LG_1LF0LA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A C B [0] [1] [0;1;0] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19934_14 : ~halts (TM_from_str "1RB1LG_0LB0RC_0LD1RF_1LE0RG_1LA---_0RD0LG_0RC1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
