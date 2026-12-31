(* SBC7_11708.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11708) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_11708_00 : ~halts (TM_from_str "1RB1RE_1LC0LA_1LD0LC_1RB0LF_0RF---_1LC1RG_0LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0RA_1RD0RC_1LB0RF_0LF---_1RC1LG_0RG0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_11708_01 : ~halts (TM_from_str "1RB1RE_1LC0LA_1RG1LD_1LE0LG_0RF0RB_---0LB_0RA0RG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C G E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_11708_02 : ~halts (TM_from_str "1RB1RE_1LC0LA_1RG1LD_1LE1RB_0RF0RB_---0LB_0RA0RG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C G E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_11708_03 : ~halts (TM_from_str "1RB1RE_1LC0LB_0LD1LC_1RD1RE_0RB0RF_1RA0RG_---1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_11708_04 : ~halts (TM_from_str "1RB1RE_1LC0LB_1LE1LD_1LC0RA_1RD0LF_1LG0RE_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0RB_1RE1RD_1RC0LA_1LD0RF_1RG0LE_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11708_05 : ~halts (TM_from_str "1RB1RE_1LC0LB_1RD1LB_---0RA_1RA0RF_0RG0RD_1LE0LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B A F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;1;1;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11708_06 : ~halts (TM_from_str "1RB1RE_1LC0LB_1RD1LB_---0RA_1RA0RF_1RG0RD_1RE1RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D E (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11708_07 : ~halts (TM_from_str "1RB1RE_1LC0LB_1RD1LB_0LE0RA_0RG0RF_1RA0RD_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11708_08 : ~halts (TM_from_str "1RB1RE_1LC0LB_1RD1LB_0LE0RA_1RG0RF_1RA0RD_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11708_09 : ~halts (TM_from_str "1RB1RE_1LC0LB_1RD1LB_0LF0RA_0RG0RF_1RA0LE_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11708_10 : ~halts (TM_from_str "1RB1RE_1LC0LB_1RD1LB_0LF0RA_0RG0RF_1RA0RD_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11708_11 : ~halts (TM_from_str "1RB1RE_1LC0LB_1RD1LB_0LF0RA_0RG0RF_1RA0RD_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11708_12 : ~halts (TM_from_str "1RB1RE_1LC0LB_1RD1LB_0LF0RA_0RG0RF_1RA0RD_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11708_13 : ~halts (TM_from_str "1RB1RE_1LC0LB_1RD1LB_0LF0RA_0RG0RF_1RA0RD_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11708_14 : ~halts (TM_from_str "1RB1RE_1LC0LB_1RD1LB_0LF0RA_0RG0RF_1RA0RD_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.
