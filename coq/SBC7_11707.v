(* SBC7_11707.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11707) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=001010 d1=111010 d1a=11 *)
Lemma sbc7_11707_00 : ~halts (TM_from_str "1RB1RE_1LC---_1RD1LC_0RF0LA_0LF1LG_0LC1LE_1RA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC---_1LD1RC_0LF0RA_0RF1RG_0RC1RE_1LA0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;0;1;0] [1;1;1;0;1;0] [1;0;0;1;0;0] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001010 d1=111010 d1a=11 *)
Lemma sbc7_11707_01 : ~halts (TM_from_str "1RB1RE_1LC---_1RD1LC_1LA0LA_0LF1LG_0LC1LE_1RA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC---_1LD1RC_1RA0RA_0RF1RG_0RC1RE_1LA0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;0;1;0] [1;1;1;0;1;0] [1;0;0;1;0;0] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001010 d1=111010 d1a=11 *)
Lemma sbc7_11707_02 : ~halts (TM_from_str "1RB1RE_1LC---_1RD1LC_1LE0LA_0LF1LG_0LC1LE_1RA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC---_1LD1RC_1RE0RA_0RF1RG_0RC1RE_1LA0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;0;1;0] [1;1;1;0;1;0] [1;0;0;1;0;0] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001010 d1=111010 d1a=11 *)
Lemma sbc7_11707_03 : ~halts (TM_from_str "1RB1RE_1LC---_1RD1LC_1LG0LA_0LF1LG_0LC1LE_1RA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC---_1LD1RC_1RG0RA_0RF1RG_0RC1RE_1LA0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;0;1;0] [1;1;1;0;1;0] [1;0;0;1;0;0] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001010 d1=111010 d1a=11 *)
Lemma sbc7_11707_04 : ~halts (TM_from_str "1RB1RE_1LC---_1RD1LC_1RE0LA_0LF1LG_0LC1LE_1RA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC---_1LD1RC_1LE0RA_0RF1RG_0RC1RE_1LA0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;0;1;0] [1;1;1;0;1;0] [1;0;0;1;0;0] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11707_05 : ~halts (TM_from_str "1RB1RE_1LC---_1RE0LD_0RE1RB_0LF0RG_1LC0RD_1RA1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11707_06 : ~halts (TM_from_str "1RB1RE_1LC---_1RE0LD_0RE1RB_0LF0RG_1LC0RD_1RA1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11707_07 : ~halts (TM_from_str "1RB1RE_1LC---_1RE0LD_0RE1RF_0LF0RG_1LC0RD_1RA1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11707_08 : ~halts (TM_from_str "1RB1RE_1LC---_1RE0LD_1LC0RG_1LD0RF_1RA1RB_0LA0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11707_09 : ~halts (TM_from_str "1RB1RE_1LC---_1RF1LD_0RA0RD_1RC0LF_1RD1LG_0LF1RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11707_10 : ~halts (TM_from_str "1RB1RE_1LC---_1RG0LD_0LE0RD_0RF0LB_1RG0LA_1LE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC---_1LG0RD_0RE0LD_0LF0RB_1LG0RA_1RE0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_11707_11 : ~halts (TM_from_str "1RB1RE_1LC---_1RG0LD_0LE1LC_1RF0RF_1RC1RE_1RA1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_11707_12 : ~halts (TM_from_str "1RB1RE_1LC---_1RG0LD_1RE1LC_1RF0RF_1RC1RE_1RA1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_11707_13 : ~halts (TM_from_str "1RB1RE_1LC---_1RG0RD_0RC0LE_1LF1RB_1RC0LG_0LA0RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F C G (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11707_14 : ~halts (TM_from_str "1RB1RE_1LC---_1RG1RD_1LF1RE_0RF1RA_0LC0RG_0RD0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.
