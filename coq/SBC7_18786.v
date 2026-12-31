(* SBC7_18786.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18786) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18786_00 : ~halts (TM_from_str "1RB0LG_1LC0RE_0LG0LD_0RE---_1RF0LB_0RB0RF_1LA1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18786_01 : ~halts (TM_from_str "1RB0LG_1LC0RE_0LG1LD_0LE---_1RF0LB_0RB0RF_1LA1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18786_02 : ~halts (TM_from_str "1RB0LG_1LC0RE_0LG1LD_0RB0RD_1RD0RF_0LE---_1LA0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18786_03 : ~halts (TM_from_str "1RB0LG_1LC0RE_0RC0LD_1LA---_1RF0RE_1LA0RG_1RE1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E F [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18786_04 : ~halts (TM_from_str "1RB0LG_1LC0RE_0RE0LD_1RC1LE_0LA0RF_1LA1RC_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LE_0LE0RD_1LC1RE_0RA0LF_1RA1LC_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18786_05 : ~halts (TM_from_str "1RB0LG_1LC0RE_1LA0LD_1LA---_0LF1RE_0RG0RA_1LC1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LE_1RA0RD_1RA---_0RF1LE_0LG0LA_1RC1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C A [1] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_18786_06 : ~halts (TM_from_str "1RB0LG_1LC0RE_1LA0LD_1LC---_0RA0RF_1RE1RA_1LC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G B E [0] [1] [1;1;0] [1] [1;0;1;0;0;1] [0;0;1;0;0;1] [1;1;0;1;1;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=000001 d1=001001 d1a=001 *)
Lemma sbc7_18786_07 : ~halts (TM_from_str "1RB0LG_1LC0RE_1LA0RD_0RB1LA_1RF0RC_0LA---_1RD0LE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E C D [0] [0] [0;1;1] [0] [0;0;0;0;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] [0;0;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_18786_08 : ~halts (TM_from_str "1RB0LG_1LC0RE_1RE0LD_0LB1RB_0RA1RF_1RA0LB_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_18786_09 : ~halts (TM_from_str "1RB0LG_1LC0RE_1RE0LD_0LB1RB_0RA1RF_1RA0RC_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B C [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18786_10 : ~halts (TM_from_str "1RB0LG_1LC0RE_1RF0LD_1RA1LD_1RF0LB_1RB0RA_---1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [1] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18786_11 : ~halts (TM_from_str "1RB0LG_1LC0RE_1RF0LD_1RA1LD_1RF1LD_1RB0RA_---1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [1] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_18786_12 : ~halts (TM_from_str "1RB0LG_1LC0RF_0LA0LD_1LE1RG_1RB0RF_1RD0LC_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A G F [0] [1] [0;0;1] [1] [1;0;0;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18786_13 : ~halts (TM_from_str "1RB0LG_1LC0RF_0LD0LC_1RE0RB_1RA---_1RB1RG_0RD0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F B [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18786_14 : ~halts (TM_from_str "1RB0LG_1LC0RF_0LD0LC_1RE1RB_0RA---_1RA0LB_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B A [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.
