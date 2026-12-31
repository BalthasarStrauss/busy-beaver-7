(* SBC7_13336.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13336) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_13336_00 : ~halts (TM_from_str "1RB0LB_1LC1RE_0LD0RA_0LE1RB_1RF1RC_0RG---_0RB0RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E G F [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_13336_01 : ~halts (TM_from_str "1RB0LB_1LC1RE_0LD0RA_1RC0LE_1RF1RA_0RG---_0RB0RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C E F [1] [1] [0;0;1] [1] [0;0;0;0;1;1] [0;0;1;0;1;1] [0;0;1;0;0;1] [0;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13336_02 : ~halts (TM_from_str "1RB0LB_1LC1RE_0LD1LC_1RA1RE_0RA0RF_1RE0RG_---1RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_13336_03 : ~halts (TM_from_str "1RB0LB_1LC1RE_0LD1LC_1RA1RF_---1LD_0RA0RG_1RF0RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C G F [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_13336_04 : ~halts (TM_from_str "1RB0LB_1LC1RE_0LD1LC_1RA1RG_---0RF_1RG0RD_0RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C F G [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_13336_05 : ~halts (TM_from_str "1RB0LB_1LC1RE_0LD1LC_1RA1RG_---0RF_1RG0RD_0RA1LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C F G [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_13336_06 : ~halts (TM_from_str "1RB0LB_1LC1RE_0LE0RD_1RG1LC_1LF0RD_1LA0LB_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC1LE_0RE0LD_1LG1RC_1RF0LD_1RA0RB_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A C F [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_13336_07 : ~halts (TM_from_str "1RB0LB_1LC1RE_0LE1LD_0RA1LD_0RF0RG_1RB0RC_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C C E [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_13336_08 : ~halts (TM_from_str "1RB0LB_1LC1RE_0LE1RD_0RA1LD_0RF0RG_1RB0RA_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C A E [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1001 d1a=- *)
Lemma sbc7_13336_09 : ~halts (TM_from_str "1RB0LB_1LC1RE_0LG0LD_1LA0RF_0RA1RF_0RB---_1RA1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A A E [1] [0] [0;1] [0] [1;0;0;0] [1;0;0;1] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=0101 d1a=01 *)
Lemma sbc7_13336_10 : ~halts (TM_from_str "1RB0LB_1LC1RE_0RF0LD_1LA1RC_0LC---_1RG1RF_1LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B G F [0] [1] [1;0] [1] [1;1;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001011 d1=001010 d1a=- *)
Lemma sbc7_13336_11 : ~halts (TM_from_str "1RB0LB_1LC1RE_1LA0LD_1RC0RF_0RA0RF_1RE0RG_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B B E [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;0;1;0;1;0] [1;1;0;1;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001011 d1=001010 d1a=- *)
Lemma sbc7_13336_12 : ~halts (TM_from_str "1RB0LB_1LC1RE_1LA0LD_1RC1RG_0RA0RF_1RE0RG_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B B E [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;0;1;0;1;0] [1;1;0;1;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_13336_13 : ~halts (TM_from_str "1RB0LB_1LC1RE_1LA1LD_1LA---_0LG1LF_0LC0RG_0RA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC1LE_1RA1RD_1RA---_0RG1RF_0RC0LG_0LA0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C A [1] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_13336_14 : ~halts (TM_from_str "1RB0LB_1LC1RE_1LA1LD_1LA---_0LG1LF_0LD0RG_0RA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC1LE_1RA1RD_1RA---_0RG1RF_0RD0LG_0LA0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C A [1] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.
