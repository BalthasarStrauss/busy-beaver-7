(* SBC7_6521.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6521) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_6521_00 : ~halts (TM_from_str "1RB0RG_0LC0RE_0RD1RC_0LE1RE_1LF---_1RA0LB_0RA0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6521_01 : ~halts (TM_from_str "1RB0RG_0LC0RE_0RE0LD_1LA---_1RF1LG_1LC0RE_0LB1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC0LE_0LE0RD_1RA---_1LF1RG_1RC0LE_0RB1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6521_02 : ~halts (TM_from_str "1RB0RG_0LC0RE_0RF0LD_0RE1RG_1LB1RC_1LA0RD_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C C D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6521_03 : ~halts (TM_from_str "1RB0RG_0LC0RE_0RF0LD_1LA---_1LC0RE_1LD1RE_0LB1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC0LE_0LF0RD_1RA---_1RC0LE_1RD1LE_0RB1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6521_04 : ~halts (TM_from_str "1RB0RG_0LC0RE_0RF0RD_0LE---_1LF1RC_1LA0RG_0RE0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6521_05 : ~halts (TM_from_str "1RB0RG_0LC0RE_0RF0RD_1LA---_1LF1RC_1LA0RG_0RE0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6521_06 : ~halts (TM_from_str "1RB0RG_0LC0RE_0RF1RD_0RE---_1LF1RC_1LA0RG_0RE0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6521_07 : ~halts (TM_from_str "1RB0RG_0LC0RE_0RF1RD_1RE---_1LF1RC_1LA0RG_0RE0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0111 d1a=011 *)
Lemma sbc7_6521_08 : ~halts (TM_from_str "1RB0RG_0LC0RE_0RG1RD_1LD0LE_1RA1LF_0RF0LB_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] [0;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6521_09 : ~halts (TM_from_str "1RB0RG_0LC0RE_1LA0LD_0LC---_1LF0RF_1LA0RC_1LE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC0LE_1RA0RD_0RC---_1RF0LF_1RA0LC_1RE0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6521_10 : ~halts (TM_from_str "1RB0RG_0LC0RE_1LA0LD_0RE---_1RF0LC_1RG0RG_0RB1LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_6521_11 : ~halts (TM_from_str "1RB0RG_0LC0RE_1LA0LD_0RE---_1RF0LG_1RG0RG_0RB1LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_6521_12 : ~halts (TM_from_str "1RB0RG_0LC0RE_1LD1RC_1RA0RE_1LD1LF_0LB---_0RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C G E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_6521_13 : ~halts (TM_from_str "1RB0RG_0LC0RE_1LD1RC_1RB0LB_1RF---_0RG1LA_0RD0LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B D F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_6521_14 : ~halts (TM_from_str "1RB0RG_0LC0RE_1LD1RC_1RB0LB_1RF---_1LA0RG_0RD1LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B D F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.
