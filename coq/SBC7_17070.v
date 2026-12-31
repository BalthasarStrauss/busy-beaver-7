(* SBC7_17070.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17070) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17070_00 : ~halts (TM_from_str "1RB1RE_1LC0LE_1RA0LD_0RE0LB_1LA1RF_1RG---_1LC0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B F D [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17070_01 : ~halts (TM_from_str "1RB1RE_1LC0LE_1RD0LD_0RA0LF_0RG1LF_0LC---_1RC0RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C A G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_17070_02 : ~halts (TM_from_str "1RB1RE_1LC0LE_1RD1RC_1LB---_1RG0LF_1RD0LC_0RA0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A G [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1010 d1a=- *)
Lemma sbc7_17070_03 : ~halts (TM_from_str "1RB1RE_1LC0LF_0LD0LC_1RE1LF_0RA1LB_0RE0LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0RF_0RD0RC_1LE1RF_0LA1RB_0LE0RG_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C D [0] [1] [1;0] [1] [1;0;0;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1010 d1a=- *)
Lemma sbc7_17070_04 : ~halts (TM_from_str "1RB1RE_1LC0LF_0LD0LC_1RE1LF_0RA1LB_0RE1LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0RF_0RD0RC_1LE1RF_0LA1RB_0LE1RG_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C D [0] [1] [1;0] [1] [1;0;0;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17070_05 : ~halts (TM_from_str "1RB1RE_1LC0LF_1RE0LD_1LB0RC_0RA0RD_0LC0LG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0RF_1LE0RD_1RB0LC_0LA0LD_0RC0RG_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A B C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17070_06 : ~halts (TM_from_str "1RB1RE_1LC0LF_1RE0LD_1LB0RC_0RA0RD_0LC1LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0RF_1LE0RD_1RB0LC_0LA0LD_0RC1RG_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A B C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17070_07 : ~halts (TM_from_str "1RB1RE_1LC0LF_1RE0LD_1LB0RC_0RA0RD_0LC1LG_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0RF_1LE0RD_1RB0LC_0LA0LD_0RC1RG_1LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A B C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_17070_08 : ~halts (TM_from_str "1RB1RE_1LC0LF_1RE1LD_0LB1LF_1LB0RA_0RE1RG_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0RF_1LE1RD_0RB1RF_1RB0LA_0LE1LG_1RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C B [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_17070_09 : ~halts (TM_from_str "1RB1RE_1LC0LG_0RA1LD_0LB1RB_1RF0LF_1RA0RC_---1LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A F [0] [0] [1;0] [0] [0;1;1;0] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_17070_10 : ~halts (TM_from_str "1RB1RE_1LC0LG_0RA1LD_0LB1RB_1RF0LG_1RA0RC_---1LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A F [0] [0] [1;0] [0] [0;1;1;0] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_17070_11 : ~halts (TM_from_str "1RB1RE_1LC0LG_0RA1LD_0LB1RE_1RF0LG_1RA0RC_---1LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A F [0] [0] [1;0] [0] [0;1;1;0] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17070_12 : ~halts (TM_from_str "1RB1RE_1LC0LG_0RA1RD_1LA0RB_1LF0RF_0RD1LA_---0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B F [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=- *)
Lemma sbc7_17070_13 : ~halts (TM_from_str "1RB1RE_1LC0LG_1LD0LB_0RD1RA_0RF0RC_---0RC_0RA1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C C E [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=101 d1=100 d1a=- *)
Lemma sbc7_17070_14 : ~halts (TM_from_str "1RB1RE_1LC0LG_1LD1LB_0LE1RA_1RF0LB_1RA0LC_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0RG_1RD1RB_0RE1LA_1LF0RB_1LA0RC_---0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A C G [1] [1] [1] [1] [1;0;1] [1;0;0] [1;1;1] (@nil Sym) [0;1;1] 15000%N. Qed.
