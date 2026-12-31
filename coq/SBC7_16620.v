(* SBC7_16620.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16620) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=00111 d1=11111 d1a=11 *)
Lemma sbc7_16620_00 : ~halts (TM_from_str "1RB1RB_0LC1RE_1RD0LB_1RA1RB_1LC1RF_0RC0RG_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B B F [0] [1] [1;1;1] [1] [0;0;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16620_01 : ~halts (TM_from_str "1RB1RB_0LC1RE_1RE1LD_1RC0LE_0RF0LG_1LB0RB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0RC1LE_1LE1RD_1LC0RE_0LF0RG_1RB0LB_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16620_02 : ~halts (TM_from_str "1RB1RB_0LC1RF_---1LD_0LE0LE_1LA0LB_0RG1RB_1LB1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0RC1LF_---1RD_0RE0RE_1RA0RB_0LG1LB_1RB1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_16620_03 : ~halts (TM_from_str "1RB1RB_0LC1RF_0RA1LD_0LE0RB_1RC1LB_0RD0RG_1LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B B F [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16620_04 : ~halts (TM_from_str "1RB1RB_0LC1RF_1LD0LD_1RE0LD_0RB1LA_0RG---_1LB0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16620_05 : ~halts (TM_from_str "1RB1RB_0LC1RF_1LD1RC_1RE0LD_0RB1LA_0RG---_0LA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16620_06 : ~halts (TM_from_str "1RB1RB_0LC1RF_1LG1LD_0LE0RD_1RF0LB_1RC---_0LF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0RC1LF_1RG1RD_0RE0LD_1LF0RB_1LC---_0RF0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat D D B [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16620_07 : ~halts (TM_from_str "1RB1RB_0LC1RF_1RD1LB_0RE1LG_1RA1RC_---0LA_0RE0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16620_08 : ~halts (TM_from_str "1RB1RB_0LC1RF_1RE1LD_1LB0RB_0LB0LG_0RD0LE_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0RC1LF_1LE1RD_1RB0LB_0RB0RG_0LD0RE_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16620_09 : ~halts (TM_from_str "1RB1RB_0LC1RF_1RE1LD_1LB0RB_0RD0LG_0LD0LE_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0RC1LF_1LE1RD_1RB0LB_0LD0RG_0RD0RE_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16620_10 : ~halts (TM_from_str "1RB1RB_0LC1RG_1RE0LD_1LC1RD_---1RF_1RG0RB_0RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D G B [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_16620_11 : ~halts (TM_from_str "1RB1RB_0RC---_0LD0RB_1RE0LG_0RF0LE_1LC1RA_1RB0LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B A [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_16620_12 : ~halts (TM_from_str "1RB1RB_0RC---_0LD0RB_1RE0LG_0RF1LC_1LC1RA_1RB0LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B A [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_16620_13 : ~halts (TM_from_str "1RB1RB_0RC---_0LD0RB_1RE0LG_0RF1LC_1LC1RA_1RD0LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B A [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_16620_14 : ~halts (TM_from_str "1RB1RB_0RC---_0LD0RB_1RE1LG_0RF0LE_1LC1RA_1RG1RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B A [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.
