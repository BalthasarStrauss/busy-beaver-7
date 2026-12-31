(* SBC7_9699.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 9699) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=110001 d1=110101 d1a=1101 *)
Lemma sbc7_9699_00 : ~halts (TM_from_str "1RB1LF_0LC0RE_1LA0LD_0LC---_0RF0RB_1LD1RG_0RE1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC0LE_1RA0RD_0RC---_0LF0LB_1RD1LG_0LE1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B F D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;0;0;0;1] [1;1;0;1;0;1] [0;0;1;0;0;1] [1;1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000111 d1=010111 d1a=01 *)
Lemma sbc7_9699_01 : ~halts (TM_from_str "1RB1LF_0LC0RE_1LA0LD_0LC---_0RF0RG_1LB0RG_1LA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC0LE_1RA0RD_0RC---_0LF0LG_1RB0LG_1RA1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;1] [0;1;0;1;1;1] [0;1;0;0;1;0] [0;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=110001 d1=110101 d1a=1101 *)
Lemma sbc7_9699_02 : ~halts (TM_from_str "1RB1LF_0LC0RE_1LA0LD_0LC---_0RF0RG_1LB0RG_1LG1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC0LE_1RA0RD_0RC---_0LF0LG_1RB0LG_1RG1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G F D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;0;0;0;1] [1;1;0;1;0;1] [0;0;1;0;0;1] [1;1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_9699_03 : ~halts (TM_from_str "1RB1LF_0LC0RE_1LA0LD_0LC---_0RF0RG_1LD0RG_1LA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC0LE_1RA0RD_0RC---_0LF0LG_1RD0LG_1RA1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F D F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;0] [1;0;1;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=110001 d1=110101 d1a=1101 *)
Lemma sbc7_9699_04 : ~halts (TM_from_str "1RB1LF_0LC0RE_1LA0LD_0LC---_0RF0RG_1LD0RG_1LG1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC0LE_1RA0RD_0RC---_0LF0LG_1RD0LG_1RG1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G F D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;0;0;0;1] [1;1;0;1;0;1] [0;0;1;0;0;1] [1;1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=110001 d1=110101 d1a=1101 *)
Lemma sbc7_9699_05 : ~halts (TM_from_str "1RB1LF_0LC0RE_1LA0LD_0LC---_0RF1LE_1LB0RG_1LG1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC0LE_1RA0RD_0RC---_0LF1RE_1RB0LG_1RG1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G F D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;0;0;0;1] [1;1;0;1;0;1] [0;0;1;0;0;1] [1;1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=110001 d1=110101 d1a=1101 *)
Lemma sbc7_9699_06 : ~halts (TM_from_str "1RB1LF_0LC0RE_1LA0LD_0LC---_0RF1LE_1LD0RG_1LG1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC0LE_1RA0RD_0RC---_0LF1RE_1RD0LG_1RG1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G F D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;0;0;0;1] [1;1;0;1;0;1] [0;0;1;0;0;1] [1;1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100011 d1=101011 d1a=101 *)
Lemma sbc7_9699_07 : ~halts (TM_from_str "1RB1LF_0LC0RE_1LA0LD_0LC---_0RF1RA_1LB0RG_1LA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC0LE_1RA0RD_0RC---_0LF1LA_1RB0LG_1RA1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B A C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;0;1;1] [1;0;1;0;1;1] [1;0;0;1;0;0] [1;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111000 d1=111010 d1a=11101 *)
Lemma sbc7_9699_08 : ~halts (TM_from_str "1RB1LF_0LC0RE_1LA0LD_0LC---_0RF1RA_1LB0RG_1LG1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC0LE_1RA0RD_0RC---_0LF1LA_1RB0LG_1RG1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;0;0;0] [1;1;1;0;1;0] [0;1;0;0;1;0] [1;1;1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111000 d1=111010 d1a=11101 *)
Lemma sbc7_9699_09 : ~halts (TM_from_str "1RB1LF_0LC0RE_1LA0LD_0LC---_0RF1RA_1LD0RG_1LG1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC0LE_1RA0RD_0RC---_0LF1LA_1RD0LG_1RG1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E D C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;0;0;0] [1;1;1;0;1;0] [0;1;0;0;1;0] [1;1;1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011100 d1=011101 d1a=- *)
Lemma sbc7_9699_10 : ~halts (TM_from_str "1RB1LF_0LC0RE_1LA0LD_0LC0RD_0RF---_1LB1RG_1RA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC0LE_1RA0RD_0RC0LD_0LF---_1RB1LG_1LA1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G C A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;1;0;0] [0;1;1;1;0;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011100 d1=011101 d1a=- *)
Lemma sbc7_9699_11 : ~halts (TM_from_str "1RB1LF_0LC0RE_1LA0LD_0LC0RD_0RF---_1LD1RG_1RA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC0LE_1RA0RD_0RC0LD_0LF---_1RD1LG_1LA1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G C A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;1;0;0] [0;1;1;1;0;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_9699_12 : ~halts (TM_from_str "1RB1LF_0LC0RE_1LA0LD_0RB1LA_1LC0RD_1LG---_0LE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC0LE_1RA0RD_0LB1RA_1RC0LD_1RG---_0RE0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9699_13 : ~halts (TM_from_str "1RB1LF_0LC0RE_1LA0LD_0RB1LA_1RF0RG_1RC0RD_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9699_14 : ~halts (TM_from_str "1RB1LF_0LC0RE_1LA0LD_0RB1LA_1RF0RG_1RC0RD_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
