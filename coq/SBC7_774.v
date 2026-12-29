(* SBC7_774.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 774) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_774_00 : ~halts (TM_from_str "1RB---_1LC0RG_1LE1LD_0LB1RE_0LF0LF_0RA1LD_1RF0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_1RE1RD_0RB1LE_0RF0RF_0LA1RD_1LF0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_774_01 : ~halts (TM_from_str "1RB---_1LC0RG_1LE1LD_0LC0RF_1RE1RD_0LG0LB_1RF1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=101111 d1=111111 d1a=- *)
Lemma sbc7_774_02 : ~halts (TM_from_str "1RB---_1LC0RG_1LE1LD_0LC1LF_1RC1RB_1RB0LA_1LE0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_1RE1RD_0RC1RF_1LC1LB_1LB0RA_1RE0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E D A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011010 d1=010010 d1a=- *)
Lemma sbc7_774_03 : ~halts (TM_from_str "1RB---_1LC0RG_1LE1LD_0RE0RE_0LF0LB_0RA0RD_1RF1RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [1;0;1;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=0101 d1a=0101 *)
Lemma sbc7_774_04 : ~halts (TM_from_str "1RB---_1LC0RG_1LE1LD_0RE1RB_1RF0LC_0LC0RA_1RD1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C G B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=0101 d1a=0101 *)
Lemma sbc7_774_05 : ~halts (TM_from_str "1RB---_1LC0RG_1LE1LD_0RE1RB_1RF0LC_0LE0RA_1RD1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C G B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=0101 d1a=0101 *)
Lemma sbc7_774_06 : ~halts (TM_from_str "1RB---_1LC0RG_1LE1LD_0RE1RB_1RF0LC_1RC0RA_1RD1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C G B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_774_07 : ~halts (TM_from_str "1RB---_1LC0RG_1LE1LD_1LB0RF_1RE1RD_0LG0LB_1RF1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_774_08 : ~halts (TM_from_str "1RB---_1LC0RG_1LE1LD_1LC0RF_1RE1RD_0LG0LB_1RF1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1011 d1a=1011 *)
Lemma sbc7_774_09 : ~halts (TM_from_str "1RB---_1LC0RG_1LE1LD_1LE0RF_1RE1RD_1RB0LB_1RF1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;0;1;1] [1;0;1;0] [1;0;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_774_10 : ~halts (TM_from_str "1RB---_1LC0RG_1LE1LD_1RE0RF_0RC1RD_0LG0LB_1RF1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_774_11 : ~halts (TM_from_str "1RB---_1LC0RG_1LE1LD_1RE0RF_1RE1RD_0LG0LB_1RF1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_774_12 : ~halts (TM_from_str "1RB---_1LC0RG_1LE1RD_0RE1LD_1RF0LC_0LC0RA_0RF1LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_774_13 : ~halts (TM_from_str "1RB---_1LC0RG_1LE1RD_0RE1LD_1RF0LC_1LD0RA_0RF1LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_774_14 : ~halts (TM_from_str "1RB---_1LC0RG_1LE1RD_0RE1LE_1RF0LC_0LC0RA_0RF0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.
