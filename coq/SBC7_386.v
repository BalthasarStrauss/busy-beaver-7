(* SBC7_386.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 386) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=0010 d1a=0001 *)
Lemma sbc7_386_00 : ~halts (TM_from_str "1RB---_0RC0RB_0RD1RA_0LE1LG_1LD0LF_1RG0RD_1RE1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [0;0;1;0] [1;0;1;0] [0;0;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_386_01 : ~halts (TM_from_str "1RB---_0RC0RB_1LB1RD_0RE0RA_0LF0LD_1LG0LB_1RB1LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G B D (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_386_02 : ~halts (TM_from_str "1RB---_0RC0RB_1LB1RD_0RE0RA_0LF0LE_1LG1RD_1RB1LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G B D (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_386_03 : ~halts (TM_from_str "1RB---_0RC0RB_1LB1RD_0RE0RA_0LF0LF_1LG0LB_1RB1LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G B D (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_386_04 : ~halts (TM_from_str "1RB---_0RC0RB_1LD0RA_1RD0RE_1RF0LG_0LE0RA_1LE1LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G A B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_386_05 : ~halts (TM_from_str "1RB---_0RC0RB_1LD0RD_0LE1LA_1RB1LF_0LG0RB_1LE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LB_1RD0LD_0RE1RA_1LB1RF_0RG0LB_1RE0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_386_06 : ~halts (TM_from_str "1RB---_0RC0RB_1LD0RD_0LE1LA_1RB1LF_0LG0RC_1LE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LB_1RD0LD_0RE1RA_1LB1RF_0RG0LC_1RE0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010110 d1=011110 d1a=011 *)
Lemma sbc7_386_07 : ~halts (TM_from_str "1RB---_0RC0RB_1LD0RF_0LE0LA_0RG0LF_1RA1LE_0RD0LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D C B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;1;0] [0;1;1;1;1;0] [1;0;0;1;0;0] [0;1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010110 d1=011110 d1a=011 *)
Lemma sbc7_386_08 : ~halts (TM_from_str "1RB---_0RC0RB_1LD0RF_0LE0RC_0RG0LF_1RA1LE_1RD0LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D C B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;1;0] [0;1;1;1;1;0] [1;0;0;1;0;0] [0;1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_386_09 : ~halts (TM_from_str "1RB---_0RC0RB_1LD0RG_0LE0RA_1LF0LC_1RD0LE_1RB0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_386_10 : ~halts (TM_from_str "1RB---_0RC0RB_1LD0RG_0LE0RA_1LF0LC_1RD0LE_1RB1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_386_11 : ~halts (TM_from_str "1RB---_0RC0RB_1LD1RE_0LE0LC_1RB1LF_0LA1LG_0RG0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_386_12 : ~halts (TM_from_str "1RB---_0RC0RB_1LD1RG_0LE0RA_1LF0LC_1RC0LE_0LD1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_386_13 : ~halts (TM_from_str "1RB---_0RC0RB_1LD1RG_0LE0RA_1LF0LC_1RD0LE_0LD1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_386_14 : ~halts (TM_from_str "1RB---_0RC0RB_1RD0LB_0RE0RA_0LF0LD_1LG0LB_1RB1LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G B D (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.
