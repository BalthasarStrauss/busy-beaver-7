(* SBC7_2556.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2556) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_2556_00 : ~halts (TM_from_str "1RB0LD_0RC---_0LC1RD_0RE0LC_1LF1RG_0LA0RB_0RF1RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B D (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [0;0;1;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_2556_01 : ~halts (TM_from_str "1RB0LD_0RC---_0LC1RD_0RE0LD_1LF1RG_0LA0RB_0RF0LA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B D (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [0;0;1;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_2556_02 : ~halts (TM_from_str "1RB0LD_0RC---_0LC1RD_0RE0RC_1LF1RG_0LA0RB_0RF0LA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B D (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [0;0;1;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_2556_03 : ~halts (TM_from_str "1RB0LD_0RC---_0LC1RD_0RE0RC_1LF1RG_0LA0RB_0RF1RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B D (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [0;0;1;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_2556_04 : ~halts (TM_from_str "1RB0LD_0RC---_0LC1RD_0RE1LF_1LF1RG_0LA0RB_0RF0LA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B D (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [0;0;1;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=100010 d1=101010 d1a=101 *)
Lemma sbc7_2556_05 : ~halts (TM_from_str "1RB0LD_0RC---_0LC1RD_0RE1LF_1LF1RG_0LA0RB_0RF0LF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A D G (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [1;0;0;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=101000 d1=101010 d1a=10101 *)
Lemma sbc7_2556_06 : ~halts (TM_from_str "1RB0LD_0RC---_0LC1RD_0RE1LF_1LF1RG_0LA0RB_0RF1RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A G B (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [1;0;1;0;0;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1;0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_2556_07 : ~halts (TM_from_str "1RB0LD_0RC---_0LC1RD_0RE1RF_1LF1RG_0LA0RB_0RF0LA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B D (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [0;0;1;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_2556_08 : ~halts (TM_from_str "1RB0LD_0RC---_0LC1RD_0RE1RF_1LF1RG_0LA0RB_0RF0LD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B D (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [0;0;1;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_2556_09 : ~halts (TM_from_str "1RB0LD_0RC---_0LC1RD_0RE1RF_1LF1RG_0LA0RB_0RF1RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B D (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [0;0;1;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_2556_10 : ~halts (TM_from_str "1RB0LD_0RC---_0LD0LA_1LE1LC_1LB0RF_1LG1RF_1LD1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC---_0RD0RA_1RE1RC_1RB0LF_1RG1LF_1RD1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat F C D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_2556_11 : ~halts (TM_from_str "1RB0LD_0RC---_0LD0LB_1LE1RG_1RF1LC_1RD0RF_0RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D F (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_2556_12 : ~halts (TM_from_str "1RB0LD_0RC---_0LD0LD_1LE1RG_1RF1LC_1RD0RF_0RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D F E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=101101 d1=111111 d1a=11111 *)
Lemma sbc7_2556_13 : ~halts (TM_from_str "1RB0LD_0RC---_0LD0RD_1LE1RG_1RD1LF_0LD1LE_0RA1RC") c0.
Proof. solve_sbc7_vm 5000%N 6%nat E G C (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;0;1;1;0;1] [1;1;1;1;1;1] [1;1;1;1;1;1] [1;1;1;1;1] [1;1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2556_14 : ~halts (TM_from_str "1RB0LD_0RC---_0LD0RD_1RE1LG_1RF0LC_1LA0LC_0LE1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC---_0RD0LD_1LE1RG_1LF0RC_1RA0RC_0RE1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.
