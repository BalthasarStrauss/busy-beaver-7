(* SBC7_4578.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4578) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_4578_00 : ~halts (TM_from_str "1RB0RA_0LC---_0LD1LC_1RD1RE_1RF0RG_0LA0LC_1RE0RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C D G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4578_01 : ~halts (TM_from_str "1RB0RA_0LC---_0LF0RD_0RE0LA_1LC1RF_1RD0LG_0RE1LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F F B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4578_02 : ~halts (TM_from_str "1RB0RA_0LC---_0LF0RD_0RE0LA_1LC1RF_1RD0LG_0RE1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F F B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4578_03 : ~halts (TM_from_str "1RB0RA_0LC---_0LF0RD_0RE0LE_1LC1RF_1RG1RE_0RE0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4578_04 : ~halts (TM_from_str "1RB0RA_0LC---_0LF0RD_0RE1LC_1LC1RF_1RG0LD_0RE0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F F B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4578_05 : ~halts (TM_from_str "1RB0RA_0LC---_0RD0LB_1LE1RG_0LF0RC_1RC1LE_0RE0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4578_06 : ~halts (TM_from_str "1RB0RA_0LC---_0RD0LD_1LE1RG_0LF0RC_1RC1LE_0RE0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4578_07 : ~halts (TM_from_str "1RB0RA_0LC---_1LE0RD_1RE0LA_1LF0RG_1RC0LF_1RD0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=1111 *)
Lemma sbc7_4578_08 : ~halts (TM_from_str "1RB0RA_0LC---_1LF0LD_1LE1LC_0RF1RC_1RG1RF_1RA1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_4578_09 : ~halts (TM_from_str "1RB0RA_0LC---_1RF0LD_1LE1LC_0RF1RC_1RG0RB_1RA1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_4578_10 : ~halts (TM_from_str "1RB0RA_0LC---_1RF0LD_1LE1LC_0RF1RC_1RG1RF_1RA1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0010 d1a=- *)
Lemma sbc7_4578_11 : ~halts (TM_from_str "1RB0RA_0LC0LA_---1LD_1RE1LG_1RF0RD_1RB0LG_0LA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0RC0RA_---1RD_1LE1RG_1LF0LD_1LB0RG_0RA0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;1;0] [0;0;1;0] [1;0;1;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4578_12 : ~halts (TM_from_str "1RB0RA_0LC0LA_1LF0RD_1RE0LC_1LD1RB_1LD0LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0RC0RA_1RF0LD_1LE0RC_1RD1LB_1RD0RG_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_4578_13 : ~halts (TM_from_str "1RB0RA_0LC0LB_0LA0LD_1RE1LG_0RF1LA_0RG---_1LC1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0RC0RB_0RA0RD_1LE1RG_0LF1RA_0LG---_1RC1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G C G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000101 d1=001101 d1a=001 *)
Lemma sbc7_4578_14 : ~halts (TM_from_str "1RB0RA_0LC0LC_0RD1RC_1LE0RG_0LF1RA_1RD0LB_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B A G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;0;1] [0;0;1;1;0;1] [0;0;1;0;0;1] [0;0;1] [0;0;1] 15000%N. Qed.
