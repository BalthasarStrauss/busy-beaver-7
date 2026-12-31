(* SBC7_13607.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13607) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_13607_00 : ~halts (TM_from_str "1RB0LD_0LC0RA_1RD1LB_0LE0RG_0RF1RE_1LB1RC_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F D [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13607_01 : ~halts (TM_from_str "1RB0LD_0LC0RA_1RE1RD_1LB1RF_0RD---_0RG1RA_0LC0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13607_02 : ~halts (TM_from_str "1RB0LD_0LC0RA_1RE1RD_1LB1RF_0RD---_0RG1RB_0LC0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13607_03 : ~halts (TM_from_str "1RB0LD_0LC0RA_1RE1RD_1LB1RF_0RD---_0RG1RE_0LC0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13607_04 : ~halts (TM_from_str "1RB0LD_0LC0RA_1RE1RD_1LB1RF_0RD---_0RG1RG_0LC0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13607_05 : ~halts (TM_from_str "1RB0LD_0LC0RA_1RE1RD_1LB1RF_0RD0RE_1RG---_1RC1LE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C D G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13607_06 : ~halts (TM_from_str "1RB0LD_0LC0RB_0RE0LD_1LE---_1RF0LB_1LA1LG_0LF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RC0LB_0LE0RD_1RE---_1LF0RB_1RA1RG_0RF0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D B [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13607_07 : ~halts (TM_from_str "1RB0LD_0LC0RB_0RE0LD_1LE---_1RF0LB_1LA1RG_0LB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RC0LB_0LE0RD_1RE---_1LF0RB_1RA1LG_0RB1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G E C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_13607_08 : ~halts (TM_from_str "1RB0LD_0LC0RB_0RE0RD_1LB1LA_0RF---_1RG0LF_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B B A [1] [0] [0;1] [0] [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_13607_09 : ~halts (TM_from_str "1RB0LD_0LC0RB_0RE0RD_1LB1LA_1RF0LB_1RG1RA_1LE---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B B A [1] [0] [0;1] [0] [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_13607_10 : ~halts (TM_from_str "1RB0LD_0LC0RB_0RE0RD_1LB1LE_0RF0LD_1RG0LF_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B B A [1] [0] [0;1] [0] [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13607_11 : ~halts (TM_from_str "1RB0LD_0LC0RB_1RE0LD_1LA1RD_1RF0RG_0RA0RE_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_13607_12 : ~halts (TM_from_str "1RB0LD_0LC0RB_1RE0RD_1LB1LA_1LE0RF_---1RG_0RE1RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B B A [1] [0] [0;1] [0] [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13607_13 : ~halts (TM_from_str "1RB0LD_0LC0RC_0LF1RD_0RE0LF_1LA0RG_1RE0LF_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13607_14 : ~halts (TM_from_str "1RB0LD_0LC0RC_0LF1RD_0RE0LF_1LA0RG_1RE0LG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
