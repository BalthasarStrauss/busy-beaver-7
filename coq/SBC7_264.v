(* SBC7_264.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 264) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_264_00 : ~halts (TM_from_str "1RB---_0LC1RE_1RF1LD_0LE1RG_0RF0LB_1LB0RB_1LA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1LE_1LF1RD_0RE1LG_0LF0RB_1RB0LB_1RA1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_264_01 : ~halts (TM_from_str "1RB---_0LC1RE_1RG1LD_0LE0LG_0RF0LB_1LB0RB_0RF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1LE_1LG1RD_0RE0RG_0LF0RB_1RB0LB_0LF0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_264_02 : ~halts (TM_from_str "1RB---_0LC1RE_1RG1LD_0LE0LG_0RF0LB_1LB0RB_0RF1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1LE_1LG1RD_0RE0RG_0LF0RB_1RB0LB_0LF1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_264_03 : ~halts (TM_from_str "1RB---_0LC1RE_1RG1RD_1LD1LE_0LF0RE_0LC0RC_0RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1LE_1LG1LD_1RD1RE_0RF0LE_0RC0LC_0LA0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_264_04 : ~halts (TM_from_str "1RB---_0LC1RF_0LD1LC_1RE1RF_1RB0LA_0RE0RG_1RF0RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C F D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_264_05 : ~halts (TM_from_str "1RB---_0LC1RF_0LD1LC_1RE1RF_1RB0RB_0RG0RE_1RA0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_264_06 : ~halts (TM_from_str "1RB---_0LC1RF_0LF0LD_0LE1LD_1RA1RF_1RC0RG_1RE0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_264_07 : ~halts (TM_from_str "1RB---_0LC1RF_0LF0RD_0RE0LB_1LC1RD_1LG1LE_0LA0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1LF_0RF0LD_0LE0RB_1RC1LD_1RG1RE_0RA0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_264_08 : ~halts (TM_from_str "1RB---_0LC1RF_0LF0RD_0RE0LB_1LC1RD_1LG1LE_0LA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1LF_0RF0LD_0LE0RB_1RC1LD_1RG1RE_0RA0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_264_09 : ~halts (TM_from_str "1RB---_0LC1RF_0LF0RD_0RE0LB_1LC1RD_1LG1LE_1RF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1LF_0RF0LD_0LE0RB_1RC1LD_1RG1RE_1LF0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_264_10 : ~halts (TM_from_str "1RB---_0LC1RF_0RA1LD_0LE0LF_1LB---_0RG0RE_0RB0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B G B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_264_11 : ~halts (TM_from_str "1RB---_0LC1RF_0RA1LD_0LE0LF_1LB---_0RG0RE_1LF0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B G B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_264_12 : ~halts (TM_from_str "1RB---_0LC1RF_0RA1LD_0LE0RB_1LB---_0RG0RE_0RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B G B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_264_13 : ~halts (TM_from_str "1RB---_0LC1RF_0RA1LD_0LE0RB_1LB---_0RG0RE_1LF0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B G B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_264_14 : ~halts (TM_from_str "1RB---_0LC1RF_0RA1LD_0LE0RB_1LB0RA_0RG0RE_1RD0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B G B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.
