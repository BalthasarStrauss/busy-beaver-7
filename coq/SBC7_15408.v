(* SBC7_15408.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15408) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15408_00 : ~halts (TM_from_str "1RB1LC_0LC0RF_0RE1RD_1LA0RG_0LD0LD_1RD---_0RB0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15408_01 : ~halts (TM_from_str "1RB1LC_0LC0RF_0RE1RD_1LA0RG_0LD0LD_1RD---_0RB0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15408_02 : ~halts (TM_from_str "1RB1LC_0LC0RF_0RE1RD_1LA0RG_0LD0LD_1RD---_0RB0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15408_03 : ~halts (TM_from_str "1RB1LC_0LC0RF_0RE1RD_1LA0RG_0LD0LD_1RD---_0RB1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15408_04 : ~halts (TM_from_str "1RB1LC_0LC0RF_0RE1RD_1LA0RG_1LC0LD_1RD---_0RB0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15408_05 : ~halts (TM_from_str "1RB1LC_0LC0RF_0RE1RD_1LA0RG_1LC0LD_1RD---_0RB0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15408_06 : ~halts (TM_from_str "1RB1LC_0LC0RF_0RE1RD_1LA0RG_1LC0LD_1RD---_0RB0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15408_07 : ~halts (TM_from_str "1RB1LC_0LC0RF_0RE1RD_1LA0RG_1LC0LD_1RD---_0RB1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=111010 d1=111111 d1a=- *)
Lemma sbc7_15408_08 : ~halts (TM_from_str "1RB1LC_0LC0RF_1LD0RD_1LE0LC_1LA0LG_---0RG_1RC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC0LF_1RD0LD_1RE0RC_1RA0RG_---0LG_1LC1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat G C D [0] [0] [0;1;0] [0] [1;1;1;0;1;0] [1;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15408_09 : ~halts (TM_from_str "1RB1LC_0LC0RF_1LE0RD_0RB0LC_1RB1LG_1RC---_1RA1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1011 d1=1010 d1a=01 *)
Lemma sbc7_15408_10 : ~halts (TM_from_str "1RB1LC_0LC0RF_1LE1RD_0RC0LB_0LA0LG_1RB0LC_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC0LF_1RE1LD_0LC0RB_0RA0RG_1LB0RC_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C G [1] [1] [0;1] [1] [1;0;1;1] [1;0;1;0] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_15408_11 : ~halts (TM_from_str "1RB1LC_0LC0RF_1LE1RD_0RC0LB_0LA1LG_0RG---_0LA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC0LF_1RE1LD_0LC0RB_0RA1RG_0LG---_0RA1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A E [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15408_12 : ~halts (TM_from_str "1RB1LC_0LC0RF_1LE1RD_0RC1LB_0LA0RG_0LE1LD_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC0LF_1RE1LD_0LC1RB_0RA0LG_0RE1RD_---0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_15408_13 : ~halts (TM_from_str "1RB1LC_0LC0RF_1LE1RD_0RC1LF_0LA0LG_0LA0RB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC0LF_1RE1LD_0LC1RF_0RA0RG_0RA0LB_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A E [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_15408_14 : ~halts (TM_from_str "1RB1LC_0LC0RF_1LE1RD_0RC1LF_0RD0LG_0LA0RB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC0LF_1RE1LD_0LC1RF_0LD0RG_0RA0LB_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A E [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
