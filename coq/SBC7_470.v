(* SBC7_470.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 470) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_470_00 : ~halts (TM_from_str "1RB---_0RC0RG_1LD1RF_0LE1RE_1RD0LF_1RA1LD_1LG0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D C B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [1;0;0;1;0;0] [0;1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=101101 d1=101111 d1a=1 *)
Lemma sbc7_470_01 : ~halts (TM_from_str "1RB---_0RC0RG_1LD1RG_1LE0RA_1LF0LD_1RB0LC_0LD0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LG_1RD1LG_1RE0LA_1RF0RD_1LB0RC_0RD0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;0;1] [1;0;1;1;1;1] [0;1;0;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_470_02 : ~halts (TM_from_str "1RB---_0RC0RG_1RD0LD_0RE0LD_1LF1RG_0LC0RD_0RF1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_470_03 : ~halts (TM_from_str "1RB---_0RC0RG_1RD0LD_1LE0RA_0LF1LE_1RF1RB_1RB1RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_470_04 : ~halts (TM_from_str "1RB---_0RC0RG_1RD0LD_1LE0RF_1LC0LD_1RB1RA_0RC0RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D C A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_470_05 : ~halts (TM_from_str "1RB---_0RC0RG_1RD0LD_1LE0RF_1LC1LB_1RB1RA_0RC0RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D C A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_470_06 : ~halts (TM_from_str "1RB---_0RC0RG_1RD0LD_1LE1RA_0LF1LE_1RF1RB_1RB0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1111 d1a=1111 *)
Lemma sbc7_470_07 : ~halts (TM_from_str "1RB---_0RC0RG_1RD0LE_1RE0RA_1LF1RA_0LC1LB_0RD0LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F B D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1111 d1a=1111 *)
Lemma sbc7_470_08 : ~halts (TM_from_str "1RB---_0RC0RG_1RD0LE_1RE0RA_1LF1RA_0LC1LB_0RD1LB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F B D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1010 d1a=101 *)
Lemma sbc7_470_09 : ~halts (TM_from_str "1RB---_0RC0RG_1RD0LE_1RE0RF_1LC1LB_1RB1RA_1RF1LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_470_10 : ~halts (TM_from_str "1RB---_0RC0RG_1RD0LE_1RE1RA_1LF1RA_0LC0LG_1RD1LF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_470_11 : ~halts (TM_from_str "1RB---_0RC0RG_1RD0LF_1LD0LE_1LC1RA_0LG0RB_1RD0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_470_12 : ~halts (TM_from_str "1RB---_0RC0RG_1RD0LF_1LE1RB_1LC0LE_0LG0RB_1RD0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_470_13 : ~halts (TM_from_str "1RB---_0RC0RG_1RD0LF_1RE1RA_1LC0RA_1LG0LF_0LB0LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G B D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_470_14 : ~halts (TM_from_str "1RB---_0RC0RG_1RD0LF_1RE1RA_1LC0RA_1LG1LB_0LB0LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G B D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.
