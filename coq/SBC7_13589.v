(* SBC7_13589.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13589) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_13589_00 : ~halts (TM_from_str "1RB0LC_1RC1RE_1LA1RD_1LA---_1RF1RG_0RB0RE_0RC0LF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E F [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_13589_01 : ~halts (TM_from_str "1RB0LC_1RC1RE_1LA1RD_1LA0RE_1RC1RF_0RG0LD_---0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C C E [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_13589_02 : ~halts (TM_from_str "1RB0LC_1RC1RE_1LA1RD_1LA0RE_1RC1RF_0RG0LD_---0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C C E [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_13589_03 : ~halts (TM_from_str "1RB0LC_1RC1RE_1LA1RD_1LA0RE_1RC1RF_1RG0LD_---0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C C E [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_13589_04 : ~halts (TM_from_str "1RB0LC_1RC1RE_1LA1RD_1LA0RF_1RC---_1RC1RG_0RA0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C C F [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13589_05 : ~halts (TM_from_str "1RB0LC_1RC1RE_1LA1RD_1LA1RF_1LC---_0RA0RG_1RC0RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C F D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13589_06 : ~halts (TM_from_str "1RB0LC_1RC1RE_1LA1RD_1LA1RF_1RF---_0RA0RG_1RC0RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C F D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13589_07 : ~halts (TM_from_str "1RB0LC_1RC1RE_1LA1RD_1LA1RF_1RF---_0RA0RG_1RD0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13589_08 : ~halts (TM_from_str "1RB0LC_1RC1RE_1LD0LG_---0LE_1RF1LF_0LB1LA_0LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC1LE_1RD0RG_---0RE_1LF1RF_0RB1RA_0RE0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B F G [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_13589_09 : ~halts (TM_from_str "1RB0LC_1RC1RE_1LD1LA_0RB1LB_1RD1RF_0RB1RG_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B D [0] [0] [1;0] [0] [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_13589_10 : ~halts (TM_from_str "1RB0LC_1RC1RE_1LD1LG_1LA1LD_1RD0LF_---0RA_0RF0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC1LE_1RD1RG_1RA1RD_1LD0RF_---0LA_0LF0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D A [1] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_13589_11 : ~halts (TM_from_str "1RB0LC_1RC1RE_1LD1LG_1LA1LD_1RD0LF_---0RA_1RG0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC1LE_1RD1RG_1RA1RD_1LD0RF_---0LA_1LG0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D A [1] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_13589_12 : ~halts (TM_from_str "1RB0LC_1RC1RF_0LD---_0LE1LD_1RA1RF_0RA0RG_0LE0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G F [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_13589_13 : ~halts (TM_from_str "1RB0LC_1RC1RF_0LD---_0LE1LD_1RA1RF_0RA0RG_1RB0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G F [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_13589_14 : ~halts (TM_from_str "1RB0LC_1RC1RF_0LD---_0LE1LD_1RE1RF_0RA0RG_0LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G F [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.
