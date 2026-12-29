(* SBC7_183.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 183) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=011100 d1=111100 d1a=1 *)
Lemma sbc7_183_00 : ~halts (TM_from_str "1RB---_0LC0RA_0LF0RD_0RE0RD_1LB1RF_1RA0LG_0LA0LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;0;0] [1;1;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_183_01 : ~halts (TM_from_str "1RB---_0LC0RA_0LF0RD_0RE1LC_1LC1RF_1RG0LD_0RE0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F F B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011100 d1=111100 d1a=1 *)
Lemma sbc7_183_02 : ~halts (TM_from_str "1RB---_0LC0RA_0LF0RD_0RE1RB_1LB1RF_1RA0LG_0LA0LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;0;0] [1;1;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_183_03 : ~halts (TM_from_str "1RB---_0LC0RA_0LF0RD_0RE1RC_1LC1RF_1RG0LD_0RE0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F F B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_183_04 : ~halts (TM_from_str "1RB---_0LC0RA_0RD0LD_1LE1RG_0LF0RC_1RC1LE_0RE0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011100 d1=111100 d1a=1 *)
Lemma sbc7_183_05 : ~halts (TM_from_str "1RB---_0LC0RA_0RD0RC_1LE1RG_0LF0RF_0LG0LB_1RA1LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G A G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;0;0] [1;1;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_183_06 : ~halts (TM_from_str "1RB---_0LC0RA_0RE0RD_0RE0LB_1LF1RG_0LG0RD_1RD1LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G G B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100110 d1=100100 d1a=1 *)
Lemma sbc7_183_07 : ~halts (TM_from_str "1RB---_0LC0RA_0RG0RD_1RE0LF_1LD0RG_1LC0RA_1RA0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;1;1;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_183_08 : ~halts (TM_from_str "1RB---_0LC0RA_1LE0RD_1RE0LB_1LF0RG_1RC0LF_1RD0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_183_09 : ~halts (TM_from_str "1RB---_0LC0RB_0LE0LD_1RE1LC_1RF1RA_1RG1RF_1LC0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_183_10 : ~halts (TM_from_str "1RB---_0LC0RB_0LF0RD_0RE1LA_1LC1RG_1RD1LC_0RC1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_183_11 : ~halts (TM_from_str "1RB---_0LC0RB_0RD0LD_1RE0LF_1LD0RB_1LG1LE_0RF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LB_0LD0RD_1LE0RF_1RD0LB_1RG1RE_0LF0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_183_12 : ~halts (TM_from_str "1RB---_0LC0RB_0RD1RC_0RE1LA_1RF0LF_0LG0RA_1LE1RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F E B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_183_13 : ~halts (TM_from_str "1RB---_0LC0RB_1RD1LB_0RE0RA_1LF0RF_0LG1RD_1RA0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_183_14 : ~halts (TM_from_str "1RB---_0LC0RB_1RE1LD_0LE0LG_0RF0LB_1LB0RB_0RD1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LB_1LE1RD_0RE0RG_0LF0RB_1RB0LB_0LD1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
