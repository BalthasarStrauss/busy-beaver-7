(* SBC7_17911.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17911) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17911_00 : ~halts (TM_from_str "1RB0RD_1LC0LB_1LD1LA_1LE1RF_1RC---_1LB1RG_0LA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0RB_1RD1RA_1RE1LF_1LC---_1RB1LG_0RA0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F B A [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17911_01 : ~halts (TM_from_str "1RB0RD_1LC0LB_1LD1LA_1LE1RF_1RC---_1LB1RG_0LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0RB_1RD1RA_1RE1LF_1LC---_1RB1LG_0RA1LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G C B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17911_02 : ~halts (TM_from_str "1RB0RD_1LC0LB_1LD1LA_1LE1RF_1RC---_1LB1RG_0LG0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0RB_1RD1RA_1RE1LF_1LC---_1RB1LG_0RG0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F B A [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17911_03 : ~halts (TM_from_str "1RB0RD_1LC0LB_1LD1LA_1LE1RF_1RC---_1LB1RG_1LA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0RB_1RD1RA_1RE1LF_1LC---_1RB1LG_1RA0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F B A [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17911_04 : ~halts (TM_from_str "1RB0RD_1LC0LB_1LD1LA_1LE1RF_1RC---_1LB1RG_1LA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0RB_1RD1RA_1RE1LF_1LC---_1RB1LG_1RA1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F B A [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17911_05 : ~halts (TM_from_str "1RB0RD_1LC0LB_1LD1LA_1LE1RF_1RC---_1LB1RG_1LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0RB_1RD1RA_1RE1LF_1LC---_1RB1LG_1RA1LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F B A [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17911_06 : ~halts (TM_from_str "1RB0RD_1LC0LB_1LD1LA_1LE1RF_1RC---_1LB1RG_1LG0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0RB_1RD1RA_1RE1LF_1LC---_1RB1LG_1RG0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F B A [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1110 d1=0110 d1a=01 *)
Lemma sbc7_17911_07 : ~halts (TM_from_str "1RB0RD_1LC0LD_0RG1RD_1RC1LE_1LB0LF_1LA0LF_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0RD_0LG1LD_1LC1RE_1RB0RF_1RA0RF_---1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C F B [1] [0] [0;1] [0] [1;1;1;0] [0;1;1;0] [0;1;0;1] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=1001 d1=1010 d1a=- *)
Lemma sbc7_17911_08 : ~halts (TM_from_str "1RB0RD_1LC0LD_1RC0LD_0LE1LD_1RF1LG_0RA---_1LB1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0RD_1LC0RD_0RE1RD_1LF1RG_0LA---_1RB1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A B E [0] [1] [1;0] [1] [1;0;0;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_17911_09 : ~halts (TM_from_str "1RB0RD_1LC0LE_1LA1RA_0RB1LF_0RA1LD_0LG---_1LA0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0RE_1RA1LA_0LB1RF_0LA1RD_0RG---_1RA0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B A G [0] [1] [0;1;0] [1] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;0;0;1;0] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=000101 d1=010101 d1a=01 *)
Lemma sbc7_17911_10 : ~halts (TM_from_str "1RB0RD_1LC0LF_1LD0LB_1RE1RC_0LE0RA_1LG0RG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0RF_1RD0RB_1LE1LC_0RE0LA_1RG0LG_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A C D [0] [1] [1;0;0] [1] [0;0;0;1;0;1] [0;1;0;1;0;1] [1;0;0;1;0;0] [0;1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17911_11 : ~halts (TM_from_str "1RB0RD_1LC0LF_1LE0RA_1RC1LD_0RC1LF_1LG---_1LB0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0RF_1RE0LA_1LC1RD_0LC1RF_1RG---_1RB0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D G F [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_17911_12 : ~halts (TM_from_str "1RB0RD_1LC0LF_1LG1RA_0RE1RG_1LF0LA_1LA1LB_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0RF_1RG1LA_0LE1LG_1RF0RA_1RA1RB_1LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [0] [1] [0;1] [1] [0;1;0;1] [1;1;0;1] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1010 d1a=- *)
Lemma sbc7_17911_13 : ~halts (TM_from_str "1RB0RD_1LC0LG_0LE0LD_0LE1RF_1RF1LB_0RA---_0RB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0RG_0RE0RD_0RE1LF_1LF1RB_0LA---_0LB0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [1] [1;0] [1] [1;0;0;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1010 d1a=- *)
Lemma sbc7_17911_14 : ~halts (TM_from_str "1RB0RD_1LC0LG_0LE0LD_0LE1RF_1RF1LB_0RA---_0RB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0RG_0RE0RD_0RE1LF_1LF1RB_0LA---_0LB1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [1] [1;0] [1] [1;0;0;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [0;0;1] 15000%N. Qed.
