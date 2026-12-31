(* SBC7_16616.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16616) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_16616_00 : ~halts (TM_from_str "1RB1RB_0LC---_1RD0LD_1LE0RF_1RE1RF_1RC1LG_0RA0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D C [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16616_01 : ~halts (TM_from_str "1RB1RB_0LC---_1RE0LD_1LC1RD_1RG1RF_1RG0LG_0RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D G F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16616_02 : ~halts (TM_from_str "1RB1RB_0LC---_1RE1LD_0LE1LB_0RF0LG_1LB1RE_0LA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0RC---_1LE1RD_0RE1RB_0LF0RG_1RB1LE_0RA0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D G [1] [1] [0;0] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_16616_03 : ~halts (TM_from_str "1RB1RB_0LC---_1RF0LD_1LE1LC_0RF1RA_1RG0RB_1LG1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F G [0] [0] [1;0] [0] [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_16616_04 : ~halts (TM_from_str "1RB1RB_0LC---_1RF0LD_1LE1LC_0RF1RA_1RG0RB_1RA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F G [0] [0] [1;0] [0] [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_16616_05 : ~halts (TM_from_str "1RB1RB_0LC---_1RF0LD_1LE1LC_0RF1RA_1RG1RF_1LG1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F G [0] [0] [1;0] [0] [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_16616_06 : ~halts (TM_from_str "1RB1RB_0LC---_1RF0LD_1LE1LC_0RF1RA_1RG1RF_1RA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F G [0] [0] [1;0] [0] [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_16616_07 : ~halts (TM_from_str "1RB1RB_0LC---_1RG1LD_1LE0LC_1RE1RF_0RA0RG_0RD0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D D G [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16616_08 : ~halts (TM_from_str "1RB1RB_0LC0LA_---1LD_1LE0LG_1RF1LA_1RD0RF_0LB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0RC0RA_---1RD_1RE0RG_1LF1RA_1LD0LF_0RB0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D B [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16616_09 : ~halts (TM_from_str "1RB1RB_0LC0LF_1LD0RD_0LE1LG_1RF1LC_0RC0LD_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0RC0RF_1RD0LD_0RE1RG_1LF1RC_0LC0RD_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16616_10 : ~halts (TM_from_str "1RB1RB_0LC0LF_1LE0RD_1RC1LD_0RA1LF_1LB0LG_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0RC0RF_1RE0LD_1LC1RD_0LA1RF_1RB0RG_---1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16616_11 : ~halts (TM_from_str "1RB1RB_0LC0LF_1LE0RD_1RC1LD_0RA1LF_1LB1LG_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0RC0RF_1RE0LD_1LC1RD_0LA1RF_1RB1RG_---0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16616_12 : ~halts (TM_from_str "1RB1RB_0LC0LG_1RE0LD_1LC1RD_1RF0RB_0RA0RE_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F B [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_16616_13 : ~halts (TM_from_str "1RB1RB_0LC0LG_1RF0RD_0LE---_1LB1RC_0RE0RF_0RA1LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G F E [0] [1] [1;0] [1] [1;0;0;1] [1;0;1;1] [1;0;1;0] [1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_16616_14 : ~halts (TM_from_str "1RB1RB_0LC0RA_1LF0RD_0RE---_1LD1RC_0LG0LB_1RA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B A [0] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.
