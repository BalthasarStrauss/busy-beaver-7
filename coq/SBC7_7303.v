(* SBC7_7303.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7303) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_7303_00 : ~halts (TM_from_str "1RB1LB_1LC---_1RD1LD_0LE0RF_1LC0LB_1RG1RD_1LA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC---_1LD1RD_0RE0LF_1RC0RB_1LG1LD_1RA1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_7303_01 : ~halts (TM_from_str "1RB1LB_1LC---_1RF0LD_1LE1RG_0RA0LB_1LE0RD_0LG0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC---_1LF0RD_1RE1LG_0LA0RB_1RE0LD_0RG0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_7303_02 : ~halts (TM_from_str "1RB1LB_1LC0LA_---1LD_1RE1RB_0LD1RF_0RG1RE_0LA0RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_7303_03 : ~halts (TM_from_str "1RB1LB_1LC0LA_---1LD_1RE1RB_0LD1RF_0RG1RE_0LD0RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B E G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_7303_04 : ~halts (TM_from_str "1RB1LB_1LC0LA_---1LD_1RE1RB_0LD1RF_0RG1RE_0RA0RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B E G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_7303_05 : ~halts (TM_from_str "1RB1LB_1LC0LA_---1LD_1RE1RB_0LD1RF_0RG1RE_0RD0LF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B E G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_7303_06 : ~halts (TM_from_str "1RB1LB_1LC0LA_---1LD_1RE1RB_0LD1RF_0RG1RE_0RD0RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B E G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_7303_07 : ~halts (TM_from_str "1RB1LB_1LC0LA_---1LD_1RE1RB_0LD1RF_0RG1RE_1LF0RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B E G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_7303_08 : ~halts (TM_from_str "1RB1LB_1LC0LA_---1LD_1RE1RB_1LB1RF_0RG1RE_0RA0RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B E G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_7303_09 : ~halts (TM_from_str "1RB1LB_1LC0LA_---1LD_1RE1RB_1LC1RF_0RG1RE_0LD0RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_7303_10 : ~halts (TM_from_str "1RB1LB_1LC0LA_---1LD_1RE1RB_1LC1RF_0RG1RE_0RA0RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B E G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_7303_11 : ~halts (TM_from_str "1RB1LB_1LC0LA_---1LD_1RE1RB_1LC1RF_0RG1RE_0RD0LF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B E G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_7303_12 : ~halts (TM_from_str "1RB1LB_1LC0LA_---1LD_1RE1RB_1LC1RF_0RG1RE_0RD0RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B E G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_7303_13 : ~halts (TM_from_str "1RB1LB_1LC0LA_---1LD_1RE1RB_1LC1RF_0RG1RE_1LF0RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B E G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_7303_14 : ~halts (TM_from_str "1RB1LB_1LC0LA_1RD1LA_1RE1RD_1LA0RF_0RD0RG_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.
