(* SBC7_11505.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11505) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11505_00 : ~halts (TM_from_str "1RB1RE_0LC---_1RD0RB_0RE0LE_1LF1RG_0LA0RD_0RF0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11505_01 : ~halts (TM_from_str "1RB1RE_0LC---_1RD0RB_0RE0LE_1LF1RG_0LA0RD_0RF1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11505_02 : ~halts (TM_from_str "1RB1RE_0LC---_1RD0RB_0RE0LF_1LF1RC_0LA0RG_0RD0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_11505_03 : ~halts (TM_from_str "1RB1RE_0LC---_1RD0RB_1LA0RG_1RG1LF_0LC0LE_1RA1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11505_04 : ~halts (TM_from_str "1RB1RE_0LC---_1RD1LC_0RA1LE_0LF0LC_0RG1RF_1RA0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_11505_05 : ~halts (TM_from_str "1RB1RE_0LC---_1RD1LC_0RA1LE_0RF0LC_1RA0RG_0RA1LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_11505_06 : ~halts (TM_from_str "1RB1RE_0LC---_1RD1LC_0RA1LE_0RF0LC_1RC0RG_0RA0LF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011 d1=111 d1a=1 *)
Lemma sbc7_11505_07 : ~halts (TM_from_str "1RB1RE_0LC---_1RD1LC_1LF1RA_0RG0RD_0LG1LE_0LB0RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C D A (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;1;1] [1;1;1] [1;1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_11505_08 : ~halts (TM_from_str "1RB1RE_0LC---_1RD1LC_1RG0LE_0RG0RF_1LB0RD_1RA1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_11505_09 : ~halts (TM_from_str "1RB1RE_0LC---_1RD1LC_1RG0LE_0RG0RF_1LB0RG_1LB1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E G (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;1;0;0] [1;1;1;1] [1;1;1;1] [1;1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_11505_10 : ~halts (TM_from_str "1RB1RE_0LC---_1RD1LC_1RG0LE_0RG0RF_1LB0RG_1LC1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_11505_11 : ~halts (TM_from_str "1RB1RE_0LC---_1RD1LC_1RG0LE_0RG0RF_1LB0RG_1RA1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11505_12 : ~halts (TM_from_str "1RB1RE_0LC---_1RD1RD_0RE0LE_1LF1RG_0LA0RD_0RF0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11505_13 : ~halts (TM_from_str "1RB1RE_0LC---_1RE1LD_0LE0RA_0RF0LB_1LB0RG_0LC1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC---_1LE1RD_0RE0LA_0LF0RB_1RB0LG_0RC1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11505_14 : ~halts (TM_from_str "1RB1RE_0LC---_1RE1LD_0LE0RA_0RF0LB_1LB0RG_0LC1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC---_1LE1RD_0RE0LA_0LF0RB_1RB0LG_0RC1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
