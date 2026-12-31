(* SBC7_11255.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11255) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11255_00 : ~halts (TM_from_str "1RB1RD_0RC---_1RD0RB_1LE0RF_0LA0LE_1RG1RC_0LF0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11255_01 : ~halts (TM_from_str "1RB1RD_0RC---_1RD0RB_1LE0RF_0LA0LE_1RG1RC_1RD0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11255_02 : ~halts (TM_from_str "1RB1RD_0RC---_1RD1LG_0RE0LF_1LF0RF_0LC0LB_0LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0LC---_1LD1RG_0LE0RF_1RF0LF_0RC0RB_0RD0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_11255_03 : ~halts (TM_from_str "1RB1RD_0RC---_1RD1LG_1RE0RG_0LF0LF_0LA1LF_1RA0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_11255_04 : ~halts (TM_from_str "1RB1RD_0RC---_1RD1RB_1LE1RE_0LA0RF_1LG0LF_0LE0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0LC---_1LD1LB_1RE1LE_0RA0LF_1RG0RF_0RE0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [0;1;1;1] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1100 d1a=- *)
Lemma sbc7_11255_05 : ~halts (TM_from_str "1RB1RD_0RC---_1RD1RE_0LD0LE_1RF0RA_1LF0LG_0LA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0LC---_1LD1LE_0RD0RE_1LF0LA_1RF0RG_0RA1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C G E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;0] [1;1;0;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11255_06 : ~halts (TM_from_str "1RB1RD_0RC---_1RD1RE_0LE0LD_0RG1LF_0LA0LB_1RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F C G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11255_07 : ~halts (TM_from_str "1RB1RD_0RC---_1RD1RE_0LE0LD_0RG1LF_0LA1RD_1RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F C G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11255_08 : ~halts (TM_from_str "1RB1RD_0RC---_1RD1RE_1LC1LF_0RG0LD_0LA0RE_1RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F C G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11255_09 : ~halts (TM_from_str "1RB1RD_0RC---_1RD1RF_0LD1LE_0LA0RF_0RG0LD_1RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E C G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11255_10 : ~halts (TM_from_str "1RB1RD_0RC---_1RD1RF_0LD1LE_0LA0RF_0RG0RD_1RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E C G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11255_11 : ~halts (TM_from_str "1RB1RD_0RC---_1RD1RF_1LE1RA_0LA0RF_0RG0LD_1LC0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E C G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_11255_12 : ~halts (TM_from_str "1RB1RD_0RC---_1RD1RG_1LE1LB_0LA0RF_0RD0LD_0RE1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11255_13 : ~halts (TM_from_str "1RB1RD_0RC0LA_0LD0RE_1RE0LE_0RF1RG_1LC1RB_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11255_14 : ~halts (TM_from_str "1RB1RD_0RC0LA_0LD0RE_1RE0LE_0RF1RG_1LG1RB_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
