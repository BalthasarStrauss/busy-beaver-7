(* SBC7_12896.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12896) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_12896_00 : ~halts (TM_from_str "1RB---_0RC1LF_1LD1RF_0LE0RB_1RB0LF_1RE0RG_0LC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D A F [1] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12896_01 : ~halts (TM_from_str "1RB---_0RC1LF_1RD1LG_0RE0LF_1LF0RF_0LC1LD_0LD1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RF_1LD1RG_0LE0RF_1RF0LF_0RC1RD_0RD1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_12896_02 : ~halts (TM_from_str "1RB---_0RC1LF_1RD1RG_0LE1LF_1LB1LE_0LG0LA_0RC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RF_1LD1LG_0RE1RF_1RB1RE_0RG0RA_0LC0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C G B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_12896_03 : ~halts (TM_from_str "1RB---_0RC1LG_1LD0RF_0LE0LG_1RB1LC_0LA1RB_0LE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RG_1RD0LF_0RE0RG_1LB1RC_0RA1LB_0RE0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_12896_04 : ~halts (TM_from_str "1RB---_0RC1LG_1LD0RF_0LE0LG_1RB1LC_0LE1RB_0LE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RG_1RD0LF_0RE0RG_1LB1RC_0RE1LB_0RE0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_12896_05 : ~halts (TM_from_str "1RB---_0RC1LG_1RD0LD_0LE0RA_1LF0LE_1RD1LG_0LE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RG_1LD0RD_0RE0LA_1RF0RE_1LD1RG_0RE0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E F [0] [0] [1;0] [0] [1;1;0;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=1000 d1a=- *)
Lemma sbc7_12896_06 : ~halts (TM_from_str "1RB---_0RC1LG_1RD0LG_1RE1LG_1LF0RA_1LD0LF_0LF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RG_1LD0RG_1LE1RG_1RF0LA_1RD0RF_0RF0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D G F [1] [1] [0;1] [1] [1;0;0;1] [1;0;0;0] [0;1;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001111 d1=001101 d1a=- *)
Lemma sbc7_12896_07 : ~halts (TM_from_str "1RB---_0RC1RA_0RD0RG_1LE0LC_1LF0LG_1RC1RG_1RA0LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C A B [0] [1] [0;1;0] [1] [0;0;1;1;1;1] [0;0;1;1;0;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_12896_08 : ~halts (TM_from_str "1RB---_0RC1RA_1LD0LD_1RE1LG_0RC1RF_1RC0RB_0LE0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G C B [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_12896_09 : ~halts (TM_from_str "1RB---_0RC1RA_1LD1RF_0LE0LB_1LG0RB_1RD0LD_0RC1LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C D [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12896_10 : ~halts (TM_from_str "1RB---_0RC1RB_1LC1LD_0LE0RF_1LA0RA_0LG1LF_1LD0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LB_1RC1RD_0RE0LF_1RA0LA_0RG1RF_1RD0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B D D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12896_11 : ~halts (TM_from_str "1RB---_0RC1RB_1LC1LD_0RE0LE_1LD1LF_0LG0RD_1LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LB_1RC1RD_0LE0RE_1RD1RF_0RG0LD_1RA0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B D F [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12896_12 : ~halts (TM_from_str "1RB---_0RC1RB_1LC1LD_1LE0LF_0LA0RB_1LD0LG_1RA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LB_1RC1RD_1RE0RF_0RA0LB_1RD0RG_1LA1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B D G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12896_13 : ~halts (TM_from_str "1RB---_0RC1RB_1LC1LD_1LE0LF_0LA0RB_1LD1LG_1LE0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LB_1RC1RD_1RE0RF_0RA0LB_1RD1RG_1RE0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B D G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12896_14 : ~halts (TM_from_str "1RB---_0RC1RB_1LD0RF_0LE0LA_0RA1LF_0LG1LD_0LE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LB_1RD0LF_0RE0RA_0LA1RF_0RG1RD_0RE0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
