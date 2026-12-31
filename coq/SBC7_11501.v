(* SBC7_11501.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11501) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=110010 d1=010010 d1a=- *)
Lemma sbc7_11501_00 : ~halts (TM_from_str "1RB1RE_0LC---_0LD1LB_1RE1LG_0RF1RC_0RA0LB_1LB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC---_0RD1RB_1LE1RG_0LF1LC_0LA0RB_1RB0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;0;0;1;0] [0;1;0;0;1;0] [0;1;0;0;1;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=110010 d1=010010 d1a=- *)
Lemma sbc7_11501_01 : ~halts (TM_from_str "1RB1RE_0LC---_0LD1LB_1RE1LG_0RF1RC_0RA0LB_1LB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC---_0RD1RB_1LE1RG_0LF1LC_0LA0RB_1RB0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;0;0;1;0] [0;1;0;0;1;0] [0;1;0;0;1;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_11501_02 : ~halts (TM_from_str "1RB1RE_0LC---_0LD1LC_1RD1RE_0RF0RG_0LA0LA_1RA0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_11501_03 : ~halts (TM_from_str "1RB1RE_0LC---_0LD1LC_1RD1RE_0RF0RG_0LA0LC_1RA0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_11501_04 : ~halts (TM_from_str "1RB1RE_0LC---_0LD1LC_1RD1RE_0RF0RG_0LA0LE_1RA0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_11501_05 : ~halts (TM_from_str "1RB1RE_0LC---_0LD1LC_1RD1RE_0RF0RG_0LA0LF_1RA0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_11501_06 : ~halts (TM_from_str "1RB1RE_0LC---_0LD1LC_1RD1RE_0RF0RG_1LC0LA_1RA0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_11501_07 : ~halts (TM_from_str "1RB1RE_0LC---_0LD1LC_1RD1RE_0RF0RG_1LC0LF_1RA0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_11501_08 : ~halts (TM_from_str "1RB1RE_0LC---_0LD1LC_1RD1RE_0RF0RG_1RA0LA_0LE0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_11501_09 : ~halts (TM_from_str "1RB1RE_0LC---_0LD1LC_1RD1RE_0RF0RG_1RA0LA_0LE0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_11501_10 : ~halts (TM_from_str "1RB1RE_0LC---_0LD1LC_1RD1RE_0RF0RG_1RA0LA_1RA0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_11501_11 : ~halts (TM_from_str "1RB1RE_0LC---_0LD1LC_1RD1RE_0RF0RG_1RA0LA_1RA0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_11501_12 : ~halts (TM_from_str "1RB1RE_0LC---_0LD1LC_1RD1RE_0RF0RG_1RA0LA_1RE0RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C E A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_11501_13 : ~halts (TM_from_str "1RB1RE_0LC---_0LD1LC_1RD1RE_0RF0RG_1RB0LA_1RA0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_11501_14 : ~halts (TM_from_str "1RB1RE_0LC---_0LD1LC_1RD1RE_0RF0RG_1RB0LA_1RE0RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C E A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.
