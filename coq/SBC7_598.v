(* SBC7_598.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 598) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_598_00 : ~halts (TM_from_str "1RB---_1LC0LD_1RF0RD_1LF1RE_1RC---_0LG0RF_0RA1LB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_598_01 : ~halts (TM_from_str "1RB---_1LC0LD_1RF1RD_0LE1LB_1LB0RG_1RE1RF_0RF0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B F E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_598_02 : ~halts (TM_from_str "1RB---_1LC0LD_1RG0LD_1LE1LE_0RF1RE_0RB0LB_1RA0RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C G B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=000101 d1=010101 d1a=01 *)
Lemma sbc7_598_03 : ~halts (TM_from_str "1RB---_1LC0LD_1RG1RD_1LF1RE_0RF1RA_0LC0RB_0RD0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D F (@nil Sym) (@nil Sym) [1;0;1;0] (@nil Sym) [0;0;0;1;0;1] [0;1;0;1;0;1] [1;0;1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_598_04 : ~halts (TM_from_str "1RB---_1LC0LE_0LA0RD_1LF1RE_0RD0LF_0LG1RB_1LC1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RE_0RA0LD_1RF1LE_0LD0RF_0RG1LB_1RC1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_598_05 : ~halts (TM_from_str "1RB---_1LC0LE_0LA1RD_1LF0RE_1RD0LF_0LG0LG_1LB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RE_0RA1LD_1RF0LE_1LD0RF_0RG0RG_1RB0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E G E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000100 d1=001100 d1a=001 *)
Lemma sbc7_598_06 : ~halts (TM_from_str "1RB---_1LC0LE_0LD1RD_1RA0RE_1LF0RG_1RG0LB_0RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B A B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;0;0] [0;0;1;1;0;0] [0;1;0;0;1;0] [0;0;1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=101110 d1=101101 d1a=1 *)
Lemma sbc7_598_07 : ~halts (TM_from_str "1RB---_1LC0LE_0LE0LD_0RE0LB_1RF1RD_0RG0LD_1RA1RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D F A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;1;0] [1;0;1;1;0;1] [0;1;0;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_598_08 : ~halts (TM_from_str "1RB---_1LC0LE_0LE0RD_0RF1LA_1RD1LC_1LC1RG_0RC1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_598_09 : ~halts (TM_from_str "1RB---_1LC0LE_0LE0RD_0RF1LA_1RD1LC_1LC1RG_0RC1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1010 d1=1000 d1a=- *)
Lemma sbc7_598_10 : ~halts (TM_from_str "1RB---_1LC0LE_0LE0RD_1RE0RD_1LF0RG_1LA0LB_1RD0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;0;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_598_11 : ~halts (TM_from_str "1RB---_1LC0LE_0LF0RD_0RG0LE_0LC0RF_1RD1LG_1LC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RE_0RF0LD_0LG0RE_0RC0LF_1LD1RG_1RC1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D F C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=110101 d1=101101 d1a=1 *)
Lemma sbc7_598_12 : ~halts (TM_from_str "1RB---_1LC0LE_0LG0LD_0RE0LB_1RF1RD_0RG0LD_1RA1RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D A F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;0;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_598_13 : ~halts (TM_from_str "1RB---_1LC0LE_0LG0LD_1RA0RF_0RG1LD_0RB0LC_1RF1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RE_0RG0RD_1LA0LF_0LG1RD_0LB0RC_1LF1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F G C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_598_14 : ~halts (TM_from_str "1RB---_1LC0LE_0LG1RD_0RB0RE_1RF0RA_1LF0LB_1RA0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G A B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
