(* SBC7_11210.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11210) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_11210_00 : ~halts (TM_from_str "1RB1RD_0LC---_0LF0RD_0RE0LG_1LC1RF_1RD0LD_0LA0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F F B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11210_01 : ~halts (TM_from_str "1RB1RD_0LC---_0LG0RD_1RE0LB_0RF0LC_1LC1LD_0LA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0RC---_0RG0LD_1LE0RB_0LF0RC_1RC1RD_0RA1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E G C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_11210_02 : ~halts (TM_from_str "1RB1RD_0LC---_0RA1LC_0RE1LF_1LF1RG_0LG0RA_1RC0LD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_11210_03 : ~halts (TM_from_str "1RB1RD_0LC---_0RA1LC_0RE1LF_1LF1RG_0LG0RC_1RC0LD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_11210_04 : ~halts (TM_from_str "1RB1RD_0LC---_0RD0LC_1RE0LG_1LF0RA_1LD1LE_0LE0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0RC---_0LD0RC_1LE0RG_1RF0LA_1RD1RE_0RE0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E D F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11210_05 : ~halts (TM_from_str "1RB1RD_0LC---_0RD1LD_0LE0RF_1RF1LD_0RG0LA_1RA1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11210_06 : ~halts (TM_from_str "1RB1RD_0LC---_0RD1RD_0LE0RF_1RF1LD_0RG0LA_1RA1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_11210_07 : ~halts (TM_from_str "1RB1RD_0LC---_0RF0LD_1LE1LE_1RF0LA_1RG0RC_1RA0RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E F G (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_11210_08 : ~halts (TM_from_str "1RB1RD_0LC---_1LA0LD_1RE1LG_1RF1RC_1RA0RE_0LA0LC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_11210_09 : ~halts (TM_from_str "1RB1RD_0LC---_1LA0LD_1RE1LG_1RF1RC_1RA0RE_1LF0LC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=110111 d1=111111 d1a=111 *)
Lemma sbc7_11210_10 : ~halts (TM_from_str "1RB1RD_0LC---_1LA0LD_1RE1LG_1RF1RC_1RA0RE_1RG0LC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G A F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;0;1;1;1] [1;1;1;1;1;1] [1;0;0;1;0;0] [1;1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=1100 d1a=- *)
Lemma sbc7_11210_11 : ~halts (TM_from_str "1RB1RD_0LC---_1LD1LC_0RE1RA_1LB0RF_1RG0LE_0LA0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [1;1;0;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=1100 d1a=- *)
Lemma sbc7_11210_12 : ~halts (TM_from_str "1RB1RD_0LC---_1LD1LC_0RE1RA_1LB0RF_1RG0LE_0RE0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [1;1;0;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_11210_13 : ~halts (TM_from_str "1RB1RD_0LC---_1LE0LD_0LC0RE_1RF1LD_0RD0RG_1RA0RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C G E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_11210_14 : ~halts (TM_from_str "1RB1RD_0LC---_1LE0RD_1RC1RG_1RA0LF_1LE1LF_0RE0RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F D C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.
