(* SBC7_12416.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12416) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_12416_00 : ~halts (TM_from_str "1RB1RG_1LC1LF_0LD0LD_1RE0LE_1RB0LC_1RD0RA_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D G A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12416_01 : ~halts (TM_from_str "1RB1RG_1LC1LF_0LD0RD_1RA0LE_0RB0LC_1RD0RA_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12416_02 : ~halts (TM_from_str "1RB1RG_1LC1LF_0LE0RD_0RB0LB_1RD1LC_0RA---_0RC1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_12416_03 : ~halts (TM_from_str "1RB1RG_1LC1LF_0LE0RD_0RB0LB_1RD1RB_0RA---_0RC1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_12416_04 : ~halts (TM_from_str "1RB1RG_1LC1LF_0LE0RD_0RB0LB_1RF1LC_0RA---_0RC1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_12416_05 : ~halts (TM_from_str "1RB1RG_1LC1LF_0LE0RD_0RB0LB_1RF1RB_0RA---_0RC1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12416_06 : ~halts (TM_from_str "1RB1RG_1LC1LF_0LE0RD_0RB0LD_1RD0LD_0RA---_0RC1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12416_07 : ~halts (TM_from_str "1RB1RG_1LC1LF_0LE0RD_0RB1LC_1RD0LD_0RA---_0RC1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12416_08 : ~halts (TM_from_str "1RB1RG_1LC1LF_0LF0RD_---0LE_0LC0RA_1RG1LB_0RB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1RF_0RF0LD_---0RE_0RC0LA_1LG1RB_0LB1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G F C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12416_09 : ~halts (TM_from_str "1RB1RG_1LC1LF_0LF0RD_0RA0LE_1LC---_1RD1LC_0RC1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12416_10 : ~halts (TM_from_str "1RB1RG_1LC1LF_0LF0RD_0RA0LE_1LC---_1RD1LC_0RC1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12416_11 : ~halts (TM_from_str "1RB1RG_1LC1LF_0LF0RD_0RA0LE_1RC---_1RD1LC_0RC1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12416_12 : ~halts (TM_from_str "1RB1RG_1LC1LF_0LF0RD_0RA0LE_1RC---_1RD1LC_0RC1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_12416_13 : ~halts (TM_from_str "1RB1RG_1LC1LF_0RA1RD_0RA0RE_0LF---_0LB1LA_1RC0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12416_14 : ~halts (TM_from_str "1RB1RG_1LC1LF_0RB0LD_0LE---_1RF0LB_1LE1LA_1RF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1RF_0LB0RD_0RE---_1LF0RB_1RE1RA_1LF0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.
