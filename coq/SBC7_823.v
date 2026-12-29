(* SBC7_823.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 823) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=111001 d1=111111 d1a=1111 *)
Lemma sbc7_823_00 : ~halts (TM_from_str "1RB---_1LC1LG_1RF1RD_0RE0LC_1LF0RF_0LB1RC_0LA0LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G C F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [1;1;1;0;0;1] [1;1;1;1;1;1] [1;0;1;1;0;1] [1;1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_823_01 : ~halts (TM_from_str "1RB---_1LC1LG_1RG0RD_0RB0LE_1LF1LA_0LD0LF_1LD0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RG_1LG0LD_0LB0RE_1RF1RA_0RD0RF_1RD0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G F D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_823_02 : ~halts (TM_from_str "1RB---_1LC1RA_0LB0LD_0LE1LD_1RE1RF_1RC0RG_1RF0RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_823_03 : ~halts (TM_from_str "1RB---_1LC1RA_0LB0LD_1RE0RC_1LF1RG_1RE1LF_1RC0RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_823_04 : ~halts (TM_from_str "1RB---_1LC1RA_0LB0LD_1RE1LD_1RF1RG_1RC0RE_0LD0RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E G (@nil Sym) (@nil Sym) [1;1;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;1;1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_823_05 : ~halts (TM_from_str "1RB---_1LC1RA_0LB0LD_1RE1LD_1RF1RG_1RC0RE_0LF0RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E G (@nil Sym) (@nil Sym) [1;1;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;1;1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_823_06 : ~halts (TM_from_str "1RB---_1LC1RA_0LB0LD_1RE1LD_1RF1RG_1RC0RE_0RC0RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E G (@nil Sym) (@nil Sym) [1;1;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;1;1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_823_07 : ~halts (TM_from_str "1RB---_1LC1RA_0LB0LD_1RE1LD_1RF1RG_1RC0RE_1LD0RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E G (@nil Sym) (@nil Sym) [1;1;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;1;1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_823_08 : ~halts (TM_from_str "1RB---_1LC1RA_0LB0LD_1RE1LD_1RF1RG_1RC0RE_1LE0RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E G (@nil Sym) (@nil Sym) [1;1;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;1;1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_823_09 : ~halts (TM_from_str "1RB---_1LC1RA_0LB0LD_1RE1LD_1RF1RG_1RC0RE_1LG0RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E G (@nil Sym) (@nil Sym) [1;1;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;1;1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_823_10 : ~halts (TM_from_str "1RB---_1LC1RA_0LB0LD_1RE1LD_1RF1RG_1RC0RE_1RD0RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E G (@nil Sym) (@nil Sym) [1;1;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;1;1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_823_11 : ~halts (TM_from_str "1RB---_1LC1RA_0LB0LD_1RE1LD_1RF1RG_1RC0RE_1RF0RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E G (@nil Sym) (@nil Sym) [1;1;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;1;1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_823_12 : ~halts (TM_from_str "1RB---_1LC1RA_0LB0LD_1RE1LD_1RF1RG_1RC0RE_1RG0RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E G (@nil Sym) (@nil Sym) [1;1;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;1;1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_823_13 : ~halts (TM_from_str "1RB---_1LC1RA_0LE0RD_0RF0LB_1RD1LC_1LC1RG_0RC0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011110 d1=011010 d1a=- *)
Lemma sbc7_823_14 : ~halts (TM_from_str "1RB---_1LC1RA_0LF1RD_0RB0RE_1LC0RF_1LD0LG_1LC0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;1;1;0] [0;1;1;0;1;0] [1;0;0;1;0;0] (@nil Sym) [1;1;0] 15000%N. Qed.
