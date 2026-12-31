(* SBC7_18973.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18973) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18973_00 : ~halts (TM_from_str "1RB0RD_1LC1RE_0LE1LD_0RB1LG_1RD0LF_0RB0LF_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18973_01 : ~halts (TM_from_str "1RB0RD_1LC1RE_0LE1RA_0RB0LF_1RD0LD_0RB0RG_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18973_02 : ~halts (TM_from_str "1RB0RD_1LC1RE_0LE1RA_0RB0RG_1RF0LF_0RB0LD_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18973_03 : ~halts (TM_from_str "1RB0RD_1LC1RE_0LE1RA_0RB1LG_1RD0LF_0RB0LD_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18973_04 : ~halts (TM_from_str "1RB0RD_1LC1RE_0LE1RA_0RB1LG_1RD0LF_0RB0LF_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18973_05 : ~halts (TM_from_str "1RB0RD_1LC1RE_0LE1RD_0RG0LE_1RF1LC_0RB0LA_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_18973_06 : ~halts (TM_from_str "1RB0RD_1LC1RF_---1RD_0LF0LE_1LD1RE_0RA0RG_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D D F [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18973_07 : ~halts (TM_from_str "1RB0RD_1LC1RF_0LD1LC_1RE1RF_1RB---_0RG0RA_0LB0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18973_08 : ~halts (TM_from_str "1RB0RD_1LC1RF_0LD1LC_1RE1RF_1RB---_0RG0RA_1LC0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18973_09 : ~halts (TM_from_str "1RB0RD_1LC1RF_0LD1LC_1RE1RF_1RB---_0RG0RA_1LF0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18973_10 : ~halts (TM_from_str "1RB0RD_1LC1RF_0LD1LC_1RE1RF_1RB---_1RG0RA_0LC0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18973_11 : ~halts (TM_from_str "1RB0RD_1LC1RF_0LD1LC_1RE1RF_1RB---_1RG0RA_1LG0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18973_12 : ~halts (TM_from_str "1RB0RD_1LC1RF_0LD1LC_1RE1RF_1RD---_1RG0RA_1LG0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18973_13 : ~halts (TM_from_str "1RB0RD_1LC1RF_0LE0RA_0RB0RG_1RD0LD_1RD0LD_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18973_14 : ~halts (TM_from_str "1RB0RD_1LC1RF_0LE0RA_0RB0RG_1RD0LD_1RD0LE_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
