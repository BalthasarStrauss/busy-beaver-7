(* SBC7_863.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 863) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_863_00 : ~halts (TM_from_str "1RB---_1LC1RF_0LE0RD_0RB0LD_1RD0LG_0RC1RA_1RB1LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_863_01 : ~halts (TM_from_str "1RB---_1LC1RF_0LE0RD_0RB0LD_1RD0LG_0RC1RG_0RB0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_863_02 : ~halts (TM_from_str "1RB---_1LC1RF_0LE0RD_0RB0LD_1RD0LG_0RC1RG_1RB0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_863_03 : ~halts (TM_from_str "1RB---_1LC1RF_0LE0RD_0RB0LD_1RD1LG_0RC1RA_0LE1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_863_04 : ~halts (TM_from_str "1RB---_1LC1RF_0LE0RD_0RB0LD_1RD1LG_0RC1RA_0RD1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_863_05 : ~halts (TM_from_str "1RB---_1LC1RF_0LE0RD_0RB0LE_0LF1LE_1RA1RG_1RD0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_863_06 : ~halts (TM_from_str "1RB---_1LC1RF_0LE0RD_0RB1LC_1RD0LD_0RC0LG_1RA1RG") c0.
Proof. solve_sbc7_vm 5000%N 6%nat E F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_863_07 : ~halts (TM_from_str "1RB---_1LC1RF_0LE0RD_0RB1LC_1RD0LD_0RC0RG_0LG1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_863_08 : ~halts (TM_from_str "1RB---_1LC1RF_0LE0RD_0RB1LC_1RD0LD_0RC1RG_0LG1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_863_09 : ~halts (TM_from_str "1RB---_1LC1RF_0LE0RD_0RB1LC_1RD0LD_0RG1RA_0LE0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_863_10 : ~halts (TM_from_str "1RB---_1LC1RF_0LE0RD_0RB1LC_1RD0LG_0RC1RA_0RB0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_863_11 : ~halts (TM_from_str "1RB---_1LC1RF_0LE0RD_0RB1LC_1RD0LG_0RC1RA_0RB0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_863_12 : ~halts (TM_from_str "1RB---_1LC1RF_0LE0RD_0RB1LC_1RD0LG_0RC1RA_0RB0LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_863_13 : ~halts (TM_from_str "1RB---_1LC1RF_0LE0RD_0RB1LC_1RD0LG_0RC1RA_0RB1LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_863_14 : ~halts (TM_from_str "1RB---_1LC1RF_0LE0RD_0RB1LC_1RD0LG_0RC1RA_0RB1LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
