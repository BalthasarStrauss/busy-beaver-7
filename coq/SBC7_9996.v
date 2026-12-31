(* SBC7_9996.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 9996) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_9996_00 : ~halts (TM_from_str "1RB1LF_1LC0RD_0RE0RB_1RE---_1LA1RG_1RA0LE_0RF0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_9996_01 : ~halts (TM_from_str "1RB1LF_1LC0RD_0RE1LA_0LA0RC_0LB1LA_1LG---_0LD0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LD_0LE1RA_0RA0LC_0RB1RA_1RG---_0RD0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_9996_02 : ~halts (TM_from_str "1RB1LF_1LC0RD_0RF1LA_---0RE_1LC1RG_0LA1LF_0RE0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0;0] [1;1;0;0] [1;1;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=1000 d1=1001 d1a=1001 *)
Lemma sbc7_9996_03 : ~halts (TM_from_str "1RB1LF_1LC0RD_0RF1LA_---0RE_1LF1RG_0LA0LG_0RE0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F G E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0;0] [1;0;0;1] [1;1;1;1] [1;0;0;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_9996_04 : ~halts (TM_from_str "1RB1LF_1LC0RD_0RF1LA_---0RE_1LF1RG_0LA1LF_0RE0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0;0] [1;1;0;0] [1;1;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_9996_05 : ~halts (TM_from_str "1RB1LF_1LC0RD_1LA0LB_1RA0RE_1RD1RG_0RC0RA_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B D (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_9996_06 : ~halts (TM_from_str "1RB1LF_1LC0RD_1LA0LB_1RA0RE_1RD1RG_0RC0RC_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B D (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=0000 d1a=1 *)
Lemma sbc7_9996_07 : ~halts (TM_from_str "1RB1LF_1LC0RD_1LA0LC_1RE---_1RF0RA_1RC0RG_0LC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LD_1RA0RC_1LE---_1LF0LA_1LC0LG_0RC0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [0;0;0;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=0000 d1a=1 *)
Lemma sbc7_9996_08 : ~halts (TM_from_str "1RB1LF_1LC0RD_1LA0LC_1RE---_1RF0RA_1RC0RG_0LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LD_1RA0RC_1LE---_1LF0LA_1LC0LG_0RC0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [0;0;0;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=0000 d1a=1 *)
Lemma sbc7_9996_09 : ~halts (TM_from_str "1RB1LF_1LC0RD_1LA0LC_1RE---_1RF0RA_1RC0RG_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LD_1RA0RC_1LE---_1LF0LA_1LC0LG_0RC1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [0;0;0;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_9996_10 : ~halts (TM_from_str "1RB1LF_1LC0RD_1LA0RB_0RE1RB_1LB1LF_0LG---_1LB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LD_1RA0LB_0LE1LB_1RB1RF_0RG---_1RB0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=110111 d1=111111 d1a=01 *)
Lemma sbc7_9996_11 : ~halts (TM_from_str "1RB1LF_1LC0RD_1LA1LB_0RF0RE_0RG1RB_1LG0RE_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LD_1RA1RB_0LF0LE_0LG1LB_1RG0LE_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D C G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;0;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [0;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=110111 d1=111111 d1a=01 *)
Lemma sbc7_9996_12 : ~halts (TM_from_str "1RB1LF_1LC0RD_1LA1LB_0RF0RE_1LA1RB_1LG0RE_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LD_1RA1RB_0LF0LE_1RA1LB_1RG0LE_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D C G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;0;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [0;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111101 d1=111111 d1a=1101 *)
Lemma sbc7_9996_13 : ~halts (TM_from_str "1RB1LF_1LC0RD_1LA1LB_0RF0RE_1LE1RB_1LG0RE_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LD_1RA1RB_0LF0LE_1RE1LB_1RG0LE_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E F B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;1;1;0;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1;1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111101 d1=111111 d1a=- *)
Lemma sbc7_9996_14 : ~halts (TM_from_str "1RB1LF_1LC0RD_1LA1LB_0RF0RE_1RD1RB_1LG0RE_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LD_1RA1RB_0LF0LE_1LD1LB_1RG0LE_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E F B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;1;1;0;1] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.
