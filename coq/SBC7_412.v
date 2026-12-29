(* SBC7_412.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 412) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=011101 d1=111101 d1a=1 *)
Lemma sbc7_412_00 : ~halts (TM_from_str "1RB---_0RC0RA_1RD1RG_0LE0RF_1RA1LF_0LD1LC_1RA0LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;0;1] [1;1;1;1;0;1] [0;0;1;0;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_412_01 : ~halts (TM_from_str "1RB---_0RC0RB_0LD0RA_1LD1RE_1LG1RF_0RG0RC_1RC0LE") c0.
Proof. solve_sbc7_vm 5000%N 6%nat G C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_412_02 : ~halts (TM_from_str "1RB---_0RC0RB_0LD0RA_1LD1RE_1LG1RF_0RG1LD_1RC0LE") c0.
Proof. solve_sbc7_vm 5000%N 6%nat G C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_412_03 : ~halts (TM_from_str "1RB---_0RC0RB_0LD0RA_1LD1RE_1LG1RF_0RG1RF_1RC0LE") c0.
Proof. solve_sbc7_vm 5000%N 6%nat G C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_412_04 : ~halts (TM_from_str "1RB---_0RC0RB_0LD1LA_1RE0LF_1LD0RB_1LG0RB_1LD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LB_0RD1RA_1LE0RF_1RD0LB_1RG0LB_1RD0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_412_05 : ~halts (TM_from_str "1RB---_0RC0RB_0LD1LA_1RE0LG_1LF0LC_0RC0LG_1LE0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LB_0RD1RA_1LE0RG_1RF0RC_0LC0RG_1RE0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B G C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_412_06 : ~halts (TM_from_str "1RB---_0RC0RB_0LD1LA_1RE0LG_1LF0LC_1RG0LG_1LE0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LB_0RD1RA_1LE0RG_1RF0RC_1LG0RG_1RE0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_412_07 : ~halts (TM_from_str "1RB---_0RC0RB_1LB1RD_0RE0RA_0LF0LE_1LG0LB_1RB1LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F B A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_412_08 : ~halts (TM_from_str "1RB---_0RC0RB_1LB1RD_0RE0RA_0LF0LF_1LG1LB_1RB1LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G B D (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_412_09 : ~halts (TM_from_str "1RB---_0RC0RB_1LB1RD_0RE0RA_0LF0LF_1LG1RD_1RB1LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G B D (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_412_10 : ~halts (TM_from_str "1RB---_0RC0RB_1LD1RF_0LE0LD_1LG1LB_0RD0RA_1RB1LD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G B F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_412_11 : ~halts (TM_from_str "1RB---_0RC0RB_1LD1RF_0LE0LE_1LG1LB_0RD0RA_1RB1LD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G B F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_412_12 : ~halts (TM_from_str "1RB---_0RC0RB_1LD1RF_0LE0LF_1LG1LB_0RD0RA_1RB1LD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G B F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_412_13 : ~halts (TM_from_str "1RB---_0RC0RB_1RD0LB_0RE0RA_0LF0LE_1LG1LB_1RB1LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G B D (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_412_14 : ~halts (TM_from_str "1RB---_0RC0RB_1RD0LB_0RE0RA_0LF0LF_1LG1RD_1RB1LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G B D (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.
