(* SBC7_10795.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10795) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1011 d1a=11 *)
Lemma sbc7_10795_00 : ~halts (TM_from_str "1RB1RC_0LA0RF_1RD0LE_1LC1RA_1LG1LB_0RD0LD_---1LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;0;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10795_01 : ~halts (TM_from_str "1RB1RC_0LA0RF_1RD0LE_1LE0RA_1LC0LE_0RG---_0RA0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A F (@nil Sym) (@nil Sym) [0;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10795_02 : ~halts (TM_from_str "1RB1RC_0LA0RF_1RD1LE_1LC0RA_0RG1RF_0RD0LG_---0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10795_03 : ~halts (TM_from_str "1RB1RC_0LA0RG_0LC1RD_1RE0LF_1LD0RA_1LD0LE_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10795_04 : ~halts (TM_from_str "1RB1RC_0LA0RG_0LC1RD_1RE0LF_1LD0RA_1LD0LF_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10795_05 : ~halts (TM_from_str "1RB1RC_0LA0RG_0LD---_1LE1RD_1RF0LD_0LB0RA_0RF1LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10795_06 : ~halts (TM_from_str "1RB1RC_0LA0RG_0LD---_1LE1RD_1RF0LD_0LD0RA_0RF1LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10795_07 : ~halts (TM_from_str "1RB1RC_0LA0RG_0LD---_1LE1RD_1RF0LD_1LD0RA_0RF1LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10795_08 : ~halts (TM_from_str "1RB1RC_0LA0RG_0LD---_1LE1RD_1RF0LD_1RA0RA_0RF1LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_10795_09 : ~halts (TM_from_str "1RB1RC_0LA0RG_0LD0LB_1RF1LE_1LC1LF_0RA---_0RC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA0LG_0RD0RB_1LF1RE_1RC1RF_0LA---_0LC0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_10795_10 : ~halts (TM_from_str "1RB1RC_0LA0RG_0LD0LB_1RF1LE_1LC1LF_0RA---_1RF0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA0LG_0RD0RB_1LF1RE_1RC1RF_0LA---_1LF0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_10795_11 : ~halts (TM_from_str "1RB1RC_0LA0RG_0LD0LB_1RF1LE_1LC1RC_0RA---_1RF0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA0LG_0RD0RB_1LF1RE_1RC1LC_0LA---_1LF0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_10795_12 : ~halts (TM_from_str "1RB1RC_0LA0RG_0RD---_1LE0RA_0LF0RD_1LG0LD_1RD0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=0011 d1a=01 *)
Lemma sbc7_10795_13 : ~halts (TM_from_str "1RB1RC_0LA0RG_0RD---_1LE1RA_0LF0RD_1LF1LB_1RD0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [0;0;1;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0110 d1a=- *)
Lemma sbc7_10795_14 : ~halts (TM_from_str "1RB1RC_0LA0RG_0RD0LC_1LE0RA_0LF---_1LG0LD_0RD1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.
