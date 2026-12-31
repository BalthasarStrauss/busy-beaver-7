(* SBC7_10461.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10461) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_10461_00 : ~halts (TM_from_str "1RB1RA_0LC0RF_1RF0LD_0RE1RB_1LB1RG_0RE---_0RB0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10461_01 : ~halts (TM_from_str "1RB1RA_0LC0RF_1RF0LD_0RE1RB_1LB1RG_0RE---_0RB1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_10461_02 : ~halts (TM_from_str "1RB1RA_0LC0RG_0LC1RD_1LE0RA_---0LF_1LG0RB_1RA0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_10461_03 : ~halts (TM_from_str "1RB1RA_0LC0RG_0LC1RD_1LE0RA_---0LF_1LG0RC_1RA0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1100 d1a=- *)
Lemma sbc7_10461_04 : ~halts (TM_from_str "1RB1RA_0LC0RG_0RA1RD_1LE0LB_1LF0LD_1RD---_1LC1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1100 d1a=- *)
Lemma sbc7_10461_05 : ~halts (TM_from_str "1RB1RA_0LC0RG_0RA1RD_1LE0LB_1LF0LD_1RD---_1RA1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1100 d1a=- *)
Lemma sbc7_10461_06 : ~halts (TM_from_str "1RB1RA_0LC0RG_0RF1RD_1LE0LB_1LF0LD_1RD---_1RA1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=101110 d1=110110 d1a=- *)
Lemma sbc7_10461_07 : ~halts (TM_from_str "1RB1RA_0LC0RG_1LE1LD_1LB0LB_1LF0RD_0RA---_0RE1RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C G A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_10461_08 : ~halts (TM_from_str "1RB1RA_0LC0RG_1LE1RD_1LE0RA_---0LF_1LG0LC_1RA0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_10461_09 : ~halts (TM_from_str "1RB1RA_0LC0RG_1RD0LD_0RE0LG_1LB1RF_0RB0LA_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_10461_10 : ~halts (TM_from_str "1RB1RA_0LC0RG_1RD0LD_0RE1RB_1LB1RF_0RB0LA_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_10461_11 : ~halts (TM_from_str "1RB1RA_0LC0RG_1RE0LD_1LB1LF_0RA---_0RB0LB_1RE1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0RC0LG_1LE0RD_1RB1RF_0LA---_0LB0RB_1LE1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_10461_12 : ~halts (TM_from_str "1RB1RA_0LC0RG_1RE1LD_1LB0LA_0RF1LD_---0RA_0RD0RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B F B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0110 d1a=- *)
Lemma sbc7_10461_13 : ~halts (TM_from_str "1RB1RA_0LC0RG_1RF0LD_1LE0RC_0LC0LB_0RA---_1LD1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0RC0LG_1LF0RD_1RE0LC_0RC0RB_0LA---_1RD1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_10461_14 : ~halts (TM_from_str "1RB1RA_0LC1LB_1RE1LD_1LA0LC_1RF0RG_1RD1RE_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.
