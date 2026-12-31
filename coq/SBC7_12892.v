(* SBC7_12892.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12892) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=011101 d1=111101 d1a=1 *)
Lemma sbc7_12892_00 : ~halts (TM_from_str "1RB---_0RC0RA_1LD1RF_0LE1LG_0LF0RD_1RA1LD_0RG1RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F B A [0] [1] [0;1;0] [1] [0;1;1;1;0;1] [1;1;1;1;0;1] [0;1;0;0;1;0] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_12892_01 : ~halts (TM_from_str "1RB---_0RC0RC_0LD0LG_1RE0LG_1RF1RC_0RG0RA_1LC0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C C A [1] [0] [0;0] [0] [1;0;1;1] [1;0;1;0] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=010011 d1=010010 d1a=- *)
Lemma sbc7_12892_02 : ~halts (TM_from_str "1RB---_0RC0RC_0RD0LA_1RE1RF_0LF0RA_1LG1LC_1LA0LE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F B D [0] [1] [0;1;0] [1] [0;1;0;0;1;1] [0;1;0;0;1;0] [0;1;0;0;1;0] (@nil Sym) [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=010011 d1=010010 d1a=- *)
Lemma sbc7_12892_03 : ~halts (TM_from_str "1RB---_0RC0RC_0RD0LA_1RE1RF_0LF0RA_1LG1RF_1LB0LE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F B D [0] [1] [0;1;0] [1] [0;1;0;0;1;1] [0;1;0;0;1;0] [0;1;0;0;1;0] (@nil Sym) [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_12892_04 : ~halts (TM_from_str "1RB---_0RC0RD_1LA1LC_1LE0LF_1RD1LG_0RA1RE_1LB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LD_1RA1RC_1RE0RF_1LD1RG_0LA1LE_1RB0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D G E [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12892_05 : ~halts (TM_from_str "1RB---_0RC0RD_1LC1LD_1LE0LG_0LA0RF_0RC1RF_1LD1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LD_1RC1RD_1RE0RG_0RA0LF_0LC1LF_1RD1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F D B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_12892_06 : ~halts (TM_from_str "1RB---_0RC0RD_1LD1RE_0LE0RA_1RB0LF_0RC1LG_0LE1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12892_07 : ~halts (TM_from_str "1RB---_0RC0RE_0LD0LC_0LE1RD_1RG0RF_1LC1RB_1RA1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12892_08 : ~halts (TM_from_str "1RB---_0RC0RE_0LD0LD_0LE1RF_1RG0RF_1LC1RB_1RA1RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D B F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_12892_09 : ~halts (TM_from_str "1RB---_0RC0RE_0RD0LG_0LE1LA_1RF0LA_1RG1RA_1LC1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E A [1] [0] [0;1] [0] [1;1;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_12892_10 : ~halts (TM_from_str "1RB---_0RC0RE_0RD0RB_0LE1RA_1LD0LF_1RB0LG_1LF0RG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F C B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_12892_11 : ~halts (TM_from_str "1RB---_0RC0RE_0RD0RB_1LD0LE_1RC0LF_1LG1RD_1LE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LE_0LD0LB_1RD0RE_1LC0RF_1RG1LD_1RE0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E F [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_12892_12 : ~halts (TM_from_str "1RB---_0RC0RE_0RD1LE_1LA0RG_1LF0LB_0LC0LG_0LC1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LE_0LD1RE_1RA0LG_1RF0RB_0RC0RG_0RC1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=001111 d1=010111 d1a=- *)
Lemma sbc7_12892_13 : ~halts (TM_from_str "1RB---_0RC0RE_1LD0LC_1LE0LC_1LA1RF_0LG1LF_1RC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LE_1RD0RC_1RE0RC_1RA1LF_0RG1RF_1LC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F D G [1] [1] [0;1;0] [1] [0;0;1;1;1;1] [0;1;0;1;1;1] [0;1;0;0;1;0] (@nil Sym) [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12892_14 : ~halts (TM_from_str "1RB---_0RC0RE_1RD0LG_0LE1RA_1RB1RF_1RG0LB_1LC1RG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G B F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.
