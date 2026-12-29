(* SBC7_427.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 427) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=000101 d1=010101 d1a=01 *)
Lemma sbc7_427_00 : ~halts (TM_from_str "1RB---_0RC0RC_1RD0LF_1RE0RG_1LC0RA_1LD0LE_0RE0LD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F A C (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [0;0;0;1;0;1] [0;1;0;1;0;1] [0;1;0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000101 d1=010101 d1a=01 *)
Lemma sbc7_427_01 : ~halts (TM_from_str "1RB---_0RC0RC_1RD0LF_1RE0RG_1LC0RA_1LD0LF_0RE0LD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F A C (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [0;0;0;1;0;1] [0;1;0;1;0;1] [0;1;0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000101 d1=010101 d1a=01 *)
Lemma sbc7_427_02 : ~halts (TM_from_str "1RB---_0RC0RC_1RD0LF_1RE0RG_1LC0RA_1LD1LB_0RE0LD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F A C (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [0;0;0;1;0;1] [0;1;0;1;0;1] [0;1;0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_427_03 : ~halts (TM_from_str "1RB---_0RC0RC_1RD0LF_1RE1RA_1LC0RA_1LG0LF_0LB0LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G B D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_427_04 : ~halts (TM_from_str "1RB---_0RC0RC_1RD0LF_1RE1RA_1LC0RA_1LG1LB_0LB0LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G B D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_427_05 : ~halts (TM_from_str "1RB---_0RC0RC_1RD0LG_1LE1RA_1LC1RF_0RA1RG_1LC0LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G C A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_427_06 : ~halts (TM_from_str "1RB---_0RC0RC_1RD0LG_1RE1LG_1LF1RA_0RG0LC_1LF1RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C A C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_427_07 : ~halts (TM_from_str "1RB---_0RC0RC_1RD0LG_1RE1RA_1LF1RA_0RG0LC_1LF1RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C A C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_427_08 : ~halts (TM_from_str "1RB---_0RC0RC_1RD0LG_1RE1RA_1LF1RA_0RG0LC_1LF1RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C A C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_427_09 : ~halts (TM_from_str "1RB---_0RC0RC_1RD0RC_1LE1RG_1RB1LF_0LD0LG_0RF0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F D B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_427_10 : ~halts (TM_from_str "1RB---_0RC0RC_1RD0RC_1LE1RG_1RC1LF_0LD0LD_0RF0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E C G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_427_11 : ~halts (TM_from_str "1RB---_0RC0RC_1RD0RC_1LE1RG_1RC1LF_0LD0LG_0RF0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E C G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_427_12 : ~halts (TM_from_str "1RB---_0RC0RC_1RD0RC_1LE1RG_1RC1LF_1RE0LD_0RF0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E C G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=110001 d1=111101 d1a=1111 *)
Lemma sbc7_427_13 : ~halts (TM_from_str "1RB---_0RC0RC_1RD0RG_1LE0LD_0LF1LD_1RB1LC_0RA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LC_1LD0LG_1RE0RD_0RF1RD_1LB1RC_0LA1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G D C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;0;0;0;1] [1;1;1;1;0;1] [0;0;1;0;0;1] [1;1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001111 d1=111111 d1a=11 *)
Lemma sbc7_427_14 : ~halts (TM_from_str "1RB---_0RC0RC_1RD0RG_1LE0LD_1LF1LD_1RB1LC_0RA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LC_1LD0LG_1RE0RD_1RF1RD_1LB1RC_0LA0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1] [1;1;1] 15000%N. Qed.
