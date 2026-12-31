(* SBC7_12826.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12826) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12826_00 : ~halts (TM_from_str "1RB---_0LC1LG_1RE1LD_0LE1LA_0RF0LG_1LG0RG_0LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1RG_1LE1RD_0RE1RA_0LF0RG_1RG0LG_0RC0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_12826_01 : ~halts (TM_from_str "1RB---_0LC1RB_0LD0RC_1LE0LA_1RE0RF_0RG1LG_1LC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1LB_0RD0LC_1RE0RA_1LE0LF_0LG1RG_1RC1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [1] [0] [1;0] [0] [1;1;0;0] [1;1;0;1] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12826_02 : ~halts (TM_from_str "1RB---_0LC1RB_1LF0RD_0RE0LB_1LB1LA_1LD0LG_1LC0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1LB_1RF0LD_0LE0RB_1RB1RA_1RD0RG_1RC0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C G [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12826_03 : ~halts (TM_from_str "1RB---_0LC1RC_0RG0RD_0LE0RG_0LF1LE_1RA1LE_1RF1RC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E C G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=00111 d1=11111 d1a=11 *)
Lemma sbc7_12826_04 : ~halts (TM_from_str "1RB---_0LC1RD_0LD1LC_1RA1RE_0LC1RF_0RD0RG_1RC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D F [1] [1] [1;1;1] [1] [0;0;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_12826_05 : ~halts (TM_from_str "1RB---_0LC1RD_0RA1LD_0LE0RE_1LB1RF_0RG---_0RB0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B B D [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12826_06 : ~halts (TM_from_str "1RB---_0LC1RD_1LE0RD_1RC1RF_1LG0LF_1LE0RC_1LA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G F D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12826_07 : ~halts (TM_from_str "1RB---_0LC1RE_0LD1LC_1RA1RE_0RF0RG_0LA0LC_1RD0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12826_08 : ~halts (TM_from_str "1RB---_0LC1RE_0LD1LC_1RD1RE_0RF0RG_1RA0LA_1RB0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_12826_09 : ~halts (TM_from_str "1RB---_0LC1RE_0LG1RD_0LB0RA_0RF1LC_1LC1RG_1RB0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G F B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_12826_10 : ~halts (TM_from_str "1RB---_0LC1RE_1RE0LD_0RB1LF_0RF1LC_1LG0RB_0LD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1LE_1LE0RD_0LB1RF_0LF1RC_1RG0LB_0RD0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D G [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12826_11 : ~halts (TM_from_str "1RB---_0LC1RE_1RE1LD_0LE1LG_0RF0LB_1LB0RB_1LA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1LE_1LE1RD_0RE1RG_0LF0RB_1RB0LB_1RA1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat F C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1100 d1a=- *)
Lemma sbc7_12826_12 : ~halts (TM_from_str "1RB---_0LC1RF_0LF1LD_0LE0RC_1LB0RA_0RG0RE_1RA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G B [0] [0] [1;0] [0] [1;1;1;0] [1;1;0;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12826_13 : ~halts (TM_from_str "1RB---_0LC1RF_0LG1LD_1RE0LG_1LF0LB_1RC0LA_0LF0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1LF_0RG1RD_1LE0RG_1RF0RB_1LC0RA_0RF0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_12826_14 : ~halts (TM_from_str "1RB---_0LC1RF_0RA1LD_0LE1LF_1LB0RA_0RG0RE_1RD0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B B F [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.
