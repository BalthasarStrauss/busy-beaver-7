(* SBC7_10652.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10652) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0111 d1a=1 *)
Lemma sbc7_10652_00 : ~halts (TM_from_str "1RB1RB_0RC0RD_1LD---_1LE1RG_1LF0LE_1RB0LD_0LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC0LD_1RD---_1RE1LG_1RF0RE_1LB0RD_0RG0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0111 d1a=1 *)
Lemma sbc7_10652_01 : ~halts (TM_from_str "1RB1RB_0RC0RD_1LD---_1LE1RG_1LF0LE_1RB0LD_1LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC0LD_1RD---_1RE1LG_1RF0RE_1LB0RD_1RG0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=1010 d1a=101 *)
Lemma sbc7_10652_02 : ~halts (TM_from_str "1RB1RB_0RC0RD_1LD1RE_0LE---_1RG0LF_0RC0LB_0RA1RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=1111 d1a=1111 *)
Lemma sbc7_10652_03 : ~halts (TM_from_str "1RB1RB_0RC0RD_1RD0LF_1RE1LG_1LC1RA_0RC1LC_---0LC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_10652_04 : ~halts (TM_from_str "1RB1RB_0RC0RD_1RD0LG_1RE---_1LF1RA_0RD0LC_0LF1RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_10652_05 : ~halts (TM_from_str "1RB1RB_0RC0RD_1RD1LF_1RE0LG_1LF1RA_0RD0LC_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010 d1=110 d1a=1 *)
Lemma sbc7_10652_06 : ~halts (TM_from_str "1RB1RB_0RC0RD_1RD1LF_1RE0RA_0LF---_0RG1LG_1LC0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C D B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0] [1;1;0] [1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_10652_07 : ~halts (TM_from_str "1RB1RB_0RC0RE_0LD---_1LE0LD_1RG1LF_1RD0LD_1RA0RG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E G B (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_10652_08 : ~halts (TM_from_str "1RB1RB_0RC0RE_0LD---_1LE0LD_1RG1LF_1RF0LD_1RA0RG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D G E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_10652_09 : ~halts (TM_from_str "1RB1RB_0RC0RE_0LD0RG_1LE0LD_1RF0LC_1RA0RF_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D F E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_10652_10 : ~halts (TM_from_str "1RB1RB_0RC0RE_0LD1RG_1LE0LD_1RF0LC_1RA0RF_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D F E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10652_11 : ~halts (TM_from_str "1RB1RB_0RC0RE_0RD0RB_0LE1RA_1LD0LF_1RB0LG_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10652_12 : ~halts (TM_from_str "1RB1RB_0RC0RE_0RD0RB_0LE1RF_1LD0LF_1RB0LG_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F B F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_10652_13 : ~halts (TM_from_str "1RB1RB_0RC0RE_0RD1RG_1LE0RG_0LE1LF_0LA0LD_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F A C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001111 d1=111111 d1a=11111 *)
Lemma sbc7_10652_14 : ~halts (TM_from_str "1RB1RB_0RC0RE_1LD0RA_0LE---_1LG0LF_1LD0RC_1RG1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1;1;1;1] [1;1;1;1] 15000%N. Qed.
