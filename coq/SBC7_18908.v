(* SBC7_18908.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18908) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_18908_00 : ~halts (TM_from_str "1RB0RC_1LA1RE_1RD1RD_1LE0LB_1RA0LF_0LG---_1LD1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G A C [0] [1] [0;1] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1] [0;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_18908_01 : ~halts (TM_from_str "1RB0RC_1LA1RE_1RD1RD_1LE1RA_1RA0LF_0LG---_0LD1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G A C [0] [1] [0;1] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1] [0;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_18908_02 : ~halts (TM_from_str "1RB0RC_1LA1RF_1RA1RD_1LE0LF_1LA0LD_1RC0RG_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F A C [0] [1] [0;1;0] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=011111 d1=111111 d1a=111 *)
Lemma sbc7_18908_03 : ~halts (TM_from_str "1RB0RC_1LA1RF_1RA1RD_1LE0LG_0LC0LD_1RC---_0LB1LE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G A C [0] [1] [0;1;0] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1;1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=011111 d1=011011 d1a=- *)
Lemma sbc7_18908_04 : ~halts (TM_from_str "1RB0RC_1LA1RF_1RA1RD_1LE0LG_0LC0LD_1RC---_1LE0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G A C [0] [1] [0;1;0] [1] [0;1;1;1;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=111011 d1=011011 d1a=- *)
Lemma sbc7_18908_05 : ~halts (TM_from_str "1RB0RC_1LA1RF_1RA1RD_1LE0LG_0LF0LD_1RC---_1LE0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G C A [0] [1] [0;1;0] [1] [1;1;1;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=111011 d1=011011 d1a=01 *)
Lemma sbc7_18908_06 : ~halts (TM_from_str "1RB0RC_1LA1RF_1RA1RD_1LE0LG_1LF0LD_1RC---_0LC0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G C A [0] [1] [0;1;0] [1] [1;1;1;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=111011 d1=011011 d1a=01 *)
Lemma sbc7_18908_07 : ~halts (TM_from_str "1RB0RC_1LA1RF_1RA1RD_1LE0LG_1LF0LD_1RC---_1LE0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G C A [0] [1] [0;1;0] [1] [1;1;1;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_18908_08 : ~halts (TM_from_str "1RB0RC_1LA1RF_1RE0LD_1LC1RD_0RA0RB_1RA1RG_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D F E [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=111011 d1=111111 d1a=11 *)
Lemma sbc7_18908_09 : ~halts (TM_from_str "1RB0RC_1LA1RG_0LF1RD_1LE0LB_0LG0LC_0LD1LA_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G A [0] [1] [0;1] [1] [1;1;1;0;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1] [1;1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=111011 d1=111111 d1a=11 *)
Lemma sbc7_18908_10 : ~halts (TM_from_str "1RB0RC_1LA1RG_0LF1RD_1LE1RA_0LG0LC_0LD1LA_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G A [0] [1] [0;1] [1] [1;1;1;0;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1] [1;1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_18908_11 : ~halts (TM_from_str "1RB0RC_1LA1RG_0LF1RD_1LE1RA_1RA0LC_0LD1LA_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A C [0] [1] [0;1] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1] [0;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_18908_12 : ~halts (TM_from_str "1RB0RC_1LA1RG_0LF1RD_1LE1RA_1RA0LC_0LD1LA_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A C [0] [1] [0;1] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1] [0;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=100011 d1=101011 d1a=101 *)
Lemma sbc7_18908_13 : ~halts (TM_from_str "1RB0RC_1LA1RG_0RA1LD_1RD1LE_---0LF_0LG1RF_1RC0LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E G C [1] [1] [0;0;1] [1] [1;0;0;0;1;1] [1;0;1;0;1;1] [0;0;1;0;0;1] [1;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_18908_14 : ~halts (TM_from_str "1RB0RC_1LA1RG_1RA1RD_1LE---_1LA0LF_1LE0LG_1RC1LE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G A C [0] [1] [0;1;0] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1] [1;1;1;1] 15000%N. Qed.
