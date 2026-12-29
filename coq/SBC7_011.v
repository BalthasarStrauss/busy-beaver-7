(* SBC7_011.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_011_00 : ~halts (TM_from_str "1RB---_1LC0LD_0RF0LD_0LE0RE_1RC1LG_1LD1LE_0LC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RD_0LF0RD_0RE0LE_1LC1RG_1RD1RE_0RC1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_011_01 : ~halts (TM_from_str "1RB---_1LC0LD_1RD0LB_1LG0RE_1RF1RA_0RD0RF_0RG0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_011_02 : ~halts (TM_from_str "1RB---_1LC0LE_1LD1LC_1RE0LG_1RB0RF_0RD0LF_0LC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RE_1RD1RC_1LE0RG_1LB0LF_0LD0RF_0RC1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_011_03 : ~halts (TM_from_str "1RB---_1LC0LF_1LE0RD_1LF1RC_1RC1LA_1RG1LB_1LF1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RF_1RE0LD_1RF1LC_1LC1RA_1LG1RB_1RF1LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat G F B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_011_04 : ~halts (TM_from_str "1RB---_1LC0LF_1RE0LD_1LC1RF_0LD0RA_0RG1RF_0RE0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=1 *)
Lemma sbc7_011_05 : ~halts (TM_from_str "1RB---_1LC0LF_1RE1LD_1RC0LB_0RG0RA_0LC0RC_1LF1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RF_1LE1RD_1LC0RB_0LG0LA_0RC0LC_1RF1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_011_06 : ~halts (TM_from_str "1RB---_1LC0LG_1RD0LB_0LA0RE_1RF1RA_0RD1RF_0LA1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=0101 d1a=01 *)
Lemma sbc7_011_07 : ~halts (TM_from_str "1RB---_1LC0LG_1RF1RD_0LF0RE_0LF1LA_1LB0RC_1LE1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RG_1LF1LD_0RF0LE_0RF1RA_1RB0LC_1RE1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C G A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_011_08 : ~halts (TM_from_str "1RB---_1LC0RC_0LE1LD_0RB0LA_1RD1LF_0LG0RD_0RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LC_0RE1RD_0LB0RA_1LD1RF_0RG0LD_0LB0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_011_09 : ~halts (TM_from_str "1RB---_1LC0RC_0LG0RD_0RB0RE_0LF0LA_1LB0LC_1RD1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LC_0RG0LD_0LB0LE_0RF0RA_1RB0RC_1LD1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0100 d1=0110 d1a=- *)
Lemma sbc7_011_10 : ~halts (TM_from_str "1RB---_1LC0RC_0RE0LD_1RA1LF_1RD0RA_0LB0RG_0LF0LG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_011_11 : ~halts (TM_from_str "1RB---_1LC0RC_0RF0LD_1LE0LD_1RF0LD_1LG0RA_1RG1RF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_011_12 : ~halts (TM_from_str "1RB---_1LC0RC_0RF0LD_1LE0LD_1RF0LE_0LG0RA_1RA1LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_011_13 : ~halts (TM_from_str "1RB---_1LC0RC_0RF0LD_1LE0LG_1RF0LD_1LG0RA_0RE1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_011_14 : ~halts (TM_from_str "1RB---_1LC0RC_1LE1RD_0RB0LC_1RD1RF_0LD0LG_1LA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LC_1RE1LD_0LB0RC_1LD1LF_0RD0RG_1RA1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
