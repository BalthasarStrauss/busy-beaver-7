(* SBC7_11717.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11717) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=1111 d1a=1 *)
Lemma sbc7_11717_00 : ~halts (TM_from_str "1RB1RE_1LC0LF_1RE1LD_0LB1LF_1LB0RA_0RE1RG_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0RF_1LE1RD_0RB1RF_1RB0LA_0LE1LG_1RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [1;1;1;1] [1;0;1;0] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=1111 d1a=1 *)
Lemma sbc7_11717_01 : ~halts (TM_from_str "1RB1RE_1LC0LF_1RE1LD_0LB1LG_1LB0RA_0RE0RC_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0RF_1LE1RD_0RB1RG_1RB0LA_0LE0LC_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [1;1;1;1] [1;0;1;0] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=1111 d1a=1 *)
Lemma sbc7_11717_02 : ~halts (TM_from_str "1RB1RE_1LC0LF_1RE1LD_0LB1LG_1LB0RA_0RE0RC_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0RF_1LE1RD_0RB1RG_1RB0LA_0LE0LC_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [1;1;1;1] [1;0;1;0] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_11717_03 : ~halts (TM_from_str "1RB1RE_1LC0LG_0LD1LC_1RD1RE_0RB0RF_1RA0RA_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_11717_04 : ~halts (TM_from_str "1RB1RE_1LC0LG_0LD1LC_1RD1RE_0RB0RF_1RA0RD_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111110 d1=111111 d1a=- *)
Lemma sbc7_11717_05 : ~halts (TM_from_str "1RB1RE_1LC0LG_1LD1LB_1RE1LG_---0RF_1LB0RA_0LB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0RG_1RD1RB_1LE1RG_---0LF_1RB0LA_0RB0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A G B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;1;1;1;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_11717_06 : ~halts (TM_from_str "1RB1RE_1LC0LG_1LD1LC_1RA---_1RG1RF_0LB0RG_1LB0RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_11717_07 : ~halts (TM_from_str "1RB1RE_1LC0LG_1LD1LC_1RA---_1RG1RF_1LB0RG_1LB0RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_11717_08 : ~halts (TM_from_str "1RB1RE_1LC0LG_1LD1LD_0RE---_1RF0RA_1LB1LF_0LF1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0RG_1RD1RD_0LE---_1LF0LA_1RB1RF_0RF1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_11717_09 : ~halts (TM_from_str "1RB1RE_1LC0LG_1LF0RD_0RE1RD_1LE1LB_1RC---_0LA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0RG_1RF0LD_0LE1LD_1RE1RB_1LC---_0RA0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110111 d1=111111 d1a=111 *)
Lemma sbc7_11717_10 : ~halts (TM_from_str "1RB1RE_1LC0LG_1RA0LD_0LB0LE_1RF0RD_1RG---_0RA0LA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D F G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;0;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_11717_11 : ~halts (TM_from_str "1RB1RE_1LC0LG_1RA0LD_0LB0LE_1RF1LC_1RG---_0RA0LA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C A G (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [1;0;0;1;0;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11717_12 : ~halts (TM_from_str "1RB1RE_1LC0LG_1RD0LD_1LB0RA_0LF0LD_---0RA_0LE0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0RG_1LD0RD_1RB0LA_0RF0RD_---0LA_0RE0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_11717_13 : ~halts (TM_from_str "1RB1RE_1LC0LG_1RD0LD_1LB0RA_1LF0LD_---1RC_0LE0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0RG_1LD0RD_1RB0LA_1RF0RD_---1LC_0RE0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_11717_14 : ~halts (TM_from_str "1RB1RE_1LC0LG_1RD0LD_1LB0RA_1LF0LD_---1RE_0LE0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0RG_1LD0RD_1RB0LA_1RF0RD_---1LE_0RE0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.
