(* SBC7_14589.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14589) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14589_00 : ~halts (TM_from_str "1RB0RB_1RC1RC_1RD0RA_1RE0LF_0LD---_0LG1LF_1RG1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14589_01 : ~halts (TM_from_str "1RB0RB_1RC1RC_1RD0RF_0LE1RF_1RA0LD_1LE1LG_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C B [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14589_02 : ~halts (TM_from_str "1RB0RB_1RC1RC_1RD0RG_0LE---_1RA0LF_0LE1RG_1LE0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C B [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14589_03 : ~halts (TM_from_str "1RB0RB_1RC1RC_1RD0RG_0LE1RF_1RA0LD_1LE---_1LE0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C B [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14589_04 : ~halts (TM_from_str "1RB0RB_1RC1RD_0LB---_0RE0RA_1LF0LE_0LG1LF_1RG1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14589_05 : ~halts (TM_from_str "1RB0RB_1RC1RD_0LB---_1RE0RA_0LF0LF_0LG1LF_1RG1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_14589_06 : ~halts (TM_from_str "1RB0RB_1RC1RD_0LB---_1RE0RA_0LF0RG_1RE1LF_1LA1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A D [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14589_07 : ~halts (TM_from_str "1RB0RB_1RC1RD_0RD---_1RE0RA_0LF0LF_0LG1LF_1RG1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14589_08 : ~halts (TM_from_str "1RB0RB_1RC1RD_0RD0RD_1LE0RA_0LF1LE_1RA0LG_---0LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E D B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_14589_09 : ~halts (TM_from_str "1RB0RB_1RC1RD_1LA---_0RE0RA_0LF0RG_1RE1LF_1LA1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A D [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_14589_10 : ~halts (TM_from_str "1RB0RB_1RC1RD_1LB1LE_0RA0RC_---0LF_0RA1LG_0LC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B B D [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_14589_11 : ~halts (TM_from_str "1RB0RB_1RC1RD_1LB1LE_0RA0RC_---0LF_0RA1LG_0LC1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B B D [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_14589_12 : ~halts (TM_from_str "1RB0RB_1RC1RD_1RD1LE_1RE0RA_0LE0LF_0RG1LF_---0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A D [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14589_13 : ~halts (TM_from_str "1RB0RB_1RC1RE_0LD---_1RD1RE_0RF0RA_1LG0LF_0LD1LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14589_14 : ~halts (TM_from_str "1RB0RB_1RC1RE_0LD0RG_1RA1RE_0RF0RA_1LC0LF_---1LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.
