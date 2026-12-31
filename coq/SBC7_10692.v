(* SBC7_10692.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10692) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10692_00 : ~halts (TM_from_str "1RB1RB_1LC0RG_1LE0LD_0LC---_0LF0LA_0RA0RA_0RA1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC0LG_1RE0RD_0RC---_0RF0RA_0LA0LA_0LA1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10692_01 : ~halts (TM_from_str "1RB1RB_1LC0RG_1LE0LD_0LC---_0LF0LA_1RE0RA_0RA1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC0LG_1RE0RD_0RC---_0RF0RA_1LE0LA_0LA1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10692_02 : ~halts (TM_from_str "1RB1RB_1LC0RG_1LE0LD_0LC---_1LF0LA_0RA0RA_0RA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC0LG_1RE0RD_0RC---_1RF0RA_0LA0LA_0LA0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10692_03 : ~halts (TM_from_str "1RB1RB_1LC0RG_1LE0LD_0LC---_1LF0LA_0RA0RA_0RA1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC0LG_1RE0RD_0RC---_1RF0RA_0LA0LA_0LA1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10692_04 : ~halts (TM_from_str "1RB1RB_1LC0RG_1LE0LD_0LC---_1LF0LA_1LG0RA_0RA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC0LG_1RE0RD_0RC---_1RF0RA_1RG0LA_0LA0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10692_05 : ~halts (TM_from_str "1RB1RB_1LC0RG_1LE0LD_0LC---_1LF0LA_1RB0RA_0RA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC0LG_1RE0RD_0RC---_1RF0RA_1LB0LA_0LA0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10692_06 : ~halts (TM_from_str "1RB1RB_1LC0RG_1LE0LD_0LC---_1LF0LF_1RB0RA_0RA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC0LG_1RE0RD_0RC---_1RF0RF_1LB0LA_0LA0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10692_07 : ~halts (TM_from_str "1RB1RB_1LC0RG_1LE0LD_0LC---_1LF0LF_1RB0RA_1RE1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC0LG_1RE0RD_0RC---_1RF0RF_1LB0LA_1LE1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10692_08 : ~halts (TM_from_str "1RB1RB_1LC0RG_1LE0LD_0LC0LE_1LF0LA_1LG---_0RA1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC0LG_1RE0RD_0RC0RE_1RF0RA_1RG---_0LA1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10692_09 : ~halts (TM_from_str "1RB1RB_1LC0RG_1LE0LD_0LC0RE_1RF0LA_---0RG_0RA0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC0LG_1RE0RD_0RC0LE_1LF0RA_---0LG_0LA0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_10692_10 : ~halts (TM_from_str "1RB1RB_1LC0RG_1LE0LD_0LE---_0RF0LB_1LE1LA_1RF0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC0LG_1RE0RD_0RE---_0LF0RB_1RE1RA_1LF0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0000 d1=0010 d1a=1 *)
Lemma sbc7_10692_11 : ~halts (TM_from_str "1RB1RB_1LC0RG_1LE0LD_0RB0LB_1LF---_1RB1LB_1RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;0] [0;0;1;0] [1;1;1;1] [1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1111 d1a=1111 *)
Lemma sbc7_10692_12 : ~halts (TM_from_str "1RB1RB_1LC0RG_1RC1RD_1RE1LD_1RB0LF_---0LB_0RA1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0;0] [1;1;1;1] [1;1;1;1] [1;1;1;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_10692_13 : ~halts (TM_from_str "1RB1RB_1LC0RG_1RE0LD_0LB---_1RF1LE_1RD1RG_0RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=0101 d1=1111 d1a=111 *)
Lemma sbc7_10692_14 : ~halts (TM_from_str "1RB1RB_1LC0RG_1RE0LD_0LB0LD_1RF1RC_0RE0RA_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E F (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;1;0;1] [1;1;1;1] [0;0;0;0] [1;1;1] [1;0;1] 15000%N. Qed.
