(* SBC7_4871.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4871) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_4871_00 : ~halts (TM_from_str "1RB0RA_1RC---_0RD0RG_1LC0LE_1LF0LD_1RA0LD_0RE1RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F A C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_4871_01 : ~halts (TM_from_str "1RB0RA_1RC---_0RD0RG_1LC0LE_1LF0LG_1RA0LD_0RE1RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F A C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_4871_02 : ~halts (TM_from_str "1RB0RA_1RC---_0RD0RG_1LC0LE_1LF0RD_1RA0LD_0RE1RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F A C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_4871_03 : ~halts (TM_from_str "1RB0RA_1RC---_0RD0RG_1LC0LE_1LF1LF_1RA0LD_0RE1RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F A C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_4871_04 : ~halts (TM_from_str "1RB0RA_1RC---_0RD0RG_1LC1RE_1LF0LE_1RA1LD_0RE0LB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F A C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_4871_05 : ~halts (TM_from_str "1RB0RA_1RC---_1LD0LF_1RA1LE_1LG0RC_0LC1RG_0RE1RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D A C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101000 d1=101100 d1a=1011 *)
Lemma sbc7_4871_06 : ~halts (TM_from_str "1RB0RA_1RC---_1LD0LF_1RE0RD_1RF0LG_0LE0LA_1RD1LF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G B D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;0;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1;0;1;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_4871_07 : ~halts (TM_from_str "1RB0RA_1RC---_1LD0RA_0LA0LE_0LD0LF_1LG1LA_1LC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1LC---_1RD0LA_0RA0RE_0RD0RF_1RG1RA_1RC0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D G (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_4871_08 : ~halts (TM_from_str "1RB0RA_1RC---_1LD0RA_0LA0LE_0LD0LF_1LG1LC_1LC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1LC---_1RD0LA_0RA0RE_0RD0RF_1RG1RC_1RC0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D G (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_4871_09 : ~halts (TM_from_str "1RB0RA_1RC---_1LD0RA_0LA0LE_1LC0LF_1LE0LG_0LD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1LC---_1RD0LA_0RA0RE_1RC0RF_1RE0RG_0RD0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D E (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_4871_10 : ~halts (TM_from_str "1RB0RA_1RC---_1LD0RD_1RF0LE_1LG1RB_1RE0LA_0LD1LC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0000 d1=1000 d1a=101 *)
Lemma sbc7_4871_11 : ~halts (TM_from_str "1RB0RA_1RC---_1LD0RF_1RC0LE_1LC0LD_1LG0RB_1RG1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1LC---_1RD0LF_1LC0RE_1RC0RD_1RG0LB_1LG1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;0] [1;0;0;0] [1;1;1;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0000 d1=1000 d1a=101 *)
Lemma sbc7_4871_12 : ~halts (TM_from_str "1RB0RA_1RC---_1LD0RF_1RC0LE_1LC0LD_1LG0RD_1RG1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1LC---_1RD0LF_1LC0RE_1RC0RD_1RG0LD_1LG1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;0] [1;0;0;0] [1;1;1;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_4871_13 : ~halts (TM_from_str "1RB0RA_1RC---_1LD1LE_0RC0RE_0RF1RD_1LG0LF_1RA0LC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G A C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011110 d1=001110 d1a=- *)
Lemma sbc7_4871_14 : ~halts (TM_from_str "1RB0RA_1RC---_1LD1RD_1RG0LE_0RB0LF_1LC1LD_0RA0LG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C A C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;1;1;0] [0;0;1;1;1;0] [1;0;0;1;0;0] (@nil Sym) [1;1;0] 15000%N. Qed.
