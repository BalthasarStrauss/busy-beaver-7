(* SBC7_5674.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5674) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5674_00 : ~halts (TM_from_str "1RB0RD_1RC0LD_1LB1RE_1LF0RB_0LD1LA_1LB0LG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC0RD_1RB1LE_1RF0LB_0RD1RA_1RB0RG_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011 d1=010 d1a=- *)
Lemma sbc7_5674_01 : ~halts (TM_from_str "1RB0RD_1RC0LD_1LD0RF_0LE0LD_1RF0LC_1RG---_0RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D A G (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;1;1] [0;1;0] [1;0;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5674_02 : ~halts (TM_from_str "1RB0RD_1RC0LD_1RD---_0RE1LF_1LA0RG_1RE1LA_1RA0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5674_03 : ~halts (TM_from_str "1RB0RD_1RC0LD_1RD---_0RE1LF_1LA0RG_1RE1LA_1RA1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_5674_04 : ~halts (TM_from_str "1RB0RD_1RC0LD_1RD---_1RE1LG_1RF0RE_1LD1RA_0LF1LA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E A (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_5674_05 : ~halts (TM_from_str "1RB0RD_1RC0LD_1RD1LA_1LE1RG_0LB1LF_0RB0RB_1RF---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E F C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5674_06 : ~halts (TM_from_str "1RB0RD_1RC0LE_0LA---_0RE0LF_1LF1RG_0LG0RB_1RD1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_5674_07 : ~halts (TM_from_str "1RB0RD_1RC0LE_0LA---_1LE1RG_1RF1LE_1RD1LB_0RD0RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E G D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5674_08 : ~halts (TM_from_str "1RB0RD_1RC0LE_0LA0LE_1LE---_0LF0RA_0RC1LG_0LB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC0RE_0RA0RE_1RE---_0RF0LA_0LC1RG_0RB1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_5674_09 : ~halts (TM_from_str "1RB0RD_1RC0LE_0LA0LE_1LE---_0LF0RA_0RC1LG_0LB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC0RE_0RA0RE_1RE---_0RF0LA_0LC1RG_0RB1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5674_10 : ~halts (TM_from_str "1RB0RD_1RC0LE_0LA0LE_1LE---_0LF0RA_1RB1LG_0LB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC0RE_0RA0RE_1RE---_0RF0LA_1LB1RG_0RB1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5674_11 : ~halts (TM_from_str "1RB0RD_1RC0LE_0LA0LE_1LE---_0LF0RA_1RB1LG_0LB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC0RE_0RA0RE_1RE---_0RF0LA_1LB1RG_0RB1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5674_12 : ~halts (TM_from_str "1RB0RD_1RC0LE_0LD---_0RG0LE_1RA1LF_1RG1LA_1LA0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_5674_13 : ~halts (TM_from_str "1RB0RD_1RC0LE_0LD---_1LF1LA_0RG0RC_1RG0LB_1RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F G A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011101 d1=111101 d1a=1 *)
Lemma sbc7_5674_14 : ~halts (TM_from_str "1RB0RD_1RC0LE_0LD---_1LF1LA_0RG0RC_1RG0LB_1RA1RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F G A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;1;0;1] [1;1;1;1;0;1] [1;0;0;1;0;0] [1] [1;0;1] 15000%N. Qed.
