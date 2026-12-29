(* SBC7_777.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 777) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1011 d1a=1011 *)
Lemma sbc7_777_00 : ~halts (TM_from_str "1RB---_1LC0RG_1LF1LD_1RC0RE_1RB0LB_1RF1RD_1RE1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;0;1;1] [1;0;1;0] [1;0;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_777_01 : ~halts (TM_from_str "1RB---_1LC0RG_1LF1RD_0LE1LE_0RB0LC_1RB0LD_1RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_1RF1LD_0RE1RE_0LB0RC_1LB0RD_1LB0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G C D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_777_02 : ~halts (TM_from_str "1RB---_1LC0RG_1LF1RD_0RG0LE_1LE0LC_1RB0LB_1RE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_1RF1LD_0LG0RE_1RE0RC_1LB0RB_1LE0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_777_03 : ~halts (TM_from_str "1RB---_1LC0RG_1LF1RD_0RG0LE_1LE0LC_1RE0LB_1RE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_1RF1LD_0LG0RE_1RE0RC_1LE0RB_1LE0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat G C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_777_04 : ~halts (TM_from_str "1RB---_1LC0RG_1LG0LD_0RE---_0LF0RG_0LC0RA_1RE1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_1RG0RD_0LE---_0RF0LG_0RC0LA_1LE1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C G (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100010 d1=101010 d1a=101 *)
Lemma sbc7_777_05 : ~halts (TM_from_str "1RB---_1LC0RG_1LG0LD_1LE0LB_1RF1LA_0RB0RE_0RE1RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C F B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;0;1;0] [1;0;1;0;1;0] [1;0;0;1;0;0] [1;0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_777_06 : ~halts (TM_from_str "1RB---_1LC0RG_1LG0LD_1RE0LD_0LF0RA_1RA1LD_0RE1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=001 *)
Lemma sbc7_777_07 : ~halts (TM_from_str "1RB---_1LC0RG_1LG0RD_0LC0RE_1LF1LA_0LD0LD_1RB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_1RG0LD_0RC0LE_1RF1RA_0RD0RD_1LB0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat G C F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110010 d1=010010 d1a=- *)
Lemma sbc7_777_08 : ~halts (TM_from_str "1RB---_1LC0RG_1LG0RD_0RA1RE_0RF1RD_0LC0LG_0LD0LF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C D G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;0;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_777_09 : ~halts (TM_from_str "1RB---_1LC0RG_1RA0LD_1LE0LD_1RF0LD_0LC0RA_0RF0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_777_10 : ~halts (TM_from_str "1RB---_1LC0RG_1RA0LD_1LE1LG_0LF0LF_0LC1RB_1RB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_1LA0RD_1RE1RG_0RF0RF_0RC1LB_1LB1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_777_11 : ~halts (TM_from_str "1RB---_1LC0RG_1RA0LD_1LE1LG_1LF0LF_0LC1RB_1RB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_1LA0RD_1RE1RG_1RF0RF_0RC1LB_1LB1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_777_12 : ~halts (TM_from_str "1RB---_1LC0RG_1RA0LD_1LE1LG_1RF0LF_0LC1RB_1RB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_1LA0RD_1RE1RG_1LF0RF_0RC1LB_1LB1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_777_13 : ~halts (TM_from_str "1RB---_1LC0RG_1RA0LD_1LE1RF_1RF0LD_0LC0RA_0RF0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_777_14 : ~halts (TM_from_str "1RB---_1LC0RG_1RA0LD_1LE1RF_1RF0LD_0LC0RA_0RF0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.
