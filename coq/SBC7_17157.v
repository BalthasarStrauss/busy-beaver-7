(* SBC7_17157.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17157) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_17157_00 : ~halts (TM_from_str "1RB1RF_0RC0LD_1LA---_0RA1LE_0LF0LD_1RG0RC_0RA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A G [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_17157_01 : ~halts (TM_from_str "1RB1RF_0RC0LD_1LA---_0RA1LE_0LF0LD_1RG0RC_0RA0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A G [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_17157_02 : ~halts (TM_from_str "1RB1RF_0RC0LD_1LA---_0RA1RE_0LF0LD_1RG1LE_0RA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A G [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_17157_03 : ~halts (TM_from_str "1RB1RF_0RC0LD_1LD0LB_1RE1LD_1RA1LB_0RA0RG_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D G F [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17157_04 : ~halts (TM_from_str "1RB1RF_0RC0LD_1LD0LD_1RE1LD_1RA1LC_0RA0RG_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17157_05 : ~halts (TM_from_str "1RB1RF_0RC0LD_1LD0LE_1RE1LD_1RA1LB_0RA0RG_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17157_06 : ~halts (TM_from_str "1RB1RF_0RC0LD_1LD0RA_1RE1LD_1RA1LB_0RA0RG_---1LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17157_07 : ~halts (TM_from_str "1RB1RF_0RC0LD_1LD0RB_1RE1LD_1RA1LB_0RC0RG_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D F A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_17157_08 : ~halts (TM_from_str "1RB1RF_0RC0LD_1LD0RF_1RE1LD_1RA1LB_0RA0RG_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D G F [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17157_09 : ~halts (TM_from_str "1RB1RF_0RC0LD_1LD1LE_1RE1LD_1RA1LB_0RA0RG_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17157_10 : ~halts (TM_from_str "1RB1RF_0RC0LD_1LD1RA_0LE0RG_1RB0LF_0RC1RD_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17157_11 : ~halts (TM_from_str "1RB1RF_0RC0LD_1LD1RA_0LE0RG_1RF0LF_0RC1RD_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17157_12 : ~halts (TM_from_str "1RB1RF_0RC0LD_1LD1RA_0RE0RD_0RC1LF_0LG---_1RB0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_17157_13 : ~halts (TM_from_str "1RB1RF_0RC0LD_1LD1RD_1RE1LD_1RA1LB_0RA0RG_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D G F [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17157_14 : ~halts (TM_from_str "1RB1RF_0RC0LD_1LD1RG_0LE---_1RB1LF_0LB0RC_1LA1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC0RD_1RD1LG_0RE---_1LB1RF_0RB0LC_1RA1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
