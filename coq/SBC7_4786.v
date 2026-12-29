(* SBC7_4786.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4786) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_4786_00 : ~halts (TM_from_str "1RB0RA_1LC0RF_0LF0LD_0LE---_0RB1LC_1LG0RC_1RA0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_4786_01 : ~halts (TM_from_str "1RB0RA_1LC0RF_0LF0LD_0LE---_0RB1LC_1LG0RC_1RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_4786_02 : ~halts (TM_from_str "1RB0RA_1LC0RF_0LF0LD_0LE---_1RF1LC_1LG0RC_1RA0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_4786_03 : ~halts (TM_from_str "1RB0RA_1LC0RF_0LF0LD_0LE---_1RF1LC_1LG0RC_1RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4786_04 : ~halts (TM_from_str "1RB0RA_1LC0RF_0LF0LD_1LE---_1RA0LD_1RG0LB_0RB1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_4786_05 : ~halts (TM_from_str "1RB0RA_1LC0RF_0LF0LD_1LE---_1RB0LB_1LD1RG_1LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LF_0RF0RD_1RE---_1LB0RB_1RD1LG_1RA0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_4786_06 : ~halts (TM_from_str "1RB0RA_1LC0RF_0LF0LD_1LE---_1RB0LB_1LD1RG_1LA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LF_0RF0RD_1RE---_1LB0RB_1RD1LG_1RA0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_4786_07 : ~halts (TM_from_str "1RB0RA_1LC0RF_0LF0LD_1LE---_1RB0LB_1LD1RG_1LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LF_0RF0RD_1RE---_1LB0RB_1RD1LG_1RG0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_4786_08 : ~halts (TM_from_str "1RB0RA_1LC0RF_0LG0LD_0RE1LD_0LF1LG_1RA0LB_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_4786_09 : ~halts (TM_from_str "1RB0RA_1LC0RF_0LG0LD_1RE1LD_1RB1LB_1RA0LB_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4786_10 : ~halts (TM_from_str "1RB0RA_1LC0RF_0RA0LD_1LE---_1LF0LF_0LC0RG_0LD1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LF_0LA0RD_1RE---_1RF0RF_0RC0LG_0RD1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_4786_11 : ~halts (TM_from_str "1RB0RA_1LC0RF_0RA1LD_1LE1LG_0LB0LD_1RB1RF_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LF_0LA1RD_1RE1RG_0RB0RD_1LB1LF_---0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat F D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_4786_12 : ~halts (TM_from_str "1RB0RA_1LC0RF_0RA1RD_1LE0LC_---0LF_1RA1LG_1RG0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [1;1;0;1] [0;1;0;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110111 d1=111111 d1a=111 *)
Lemma sbc7_4786_13 : ~halts (TM_from_str "1RB0RA_1LC0RF_0RC0LD_0LE0LF_1RA0LG_1RE1LC_---0RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C B A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;0;1;1;1] [1;1;1;1;1;1] [1;0;0;1;0;0] [1;1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110111 d1=111111 d1a=111 *)
Lemma sbc7_4786_14 : ~halts (TM_from_str "1RB0RA_1LC0RF_0RC0LD_0LE0LF_1RA0LG_1RE1LC_---1RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C B A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;0;1;1;1] [1;1;1;1;1;1] [1;0;0;1;0;0] [1;1;1] [1;1;0] 15000%N. Qed.
