(* SBC7_11786.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11786) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_11786_00 : ~halts (TM_from_str "1RB1RE_1LC1RD_---1LA_0RG1RB_1LC0LF_1RB1LE_0LF0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_11786_01 : ~halts (TM_from_str "1RB1RE_1LC1RD_---1LA_0RG1RB_1LC0LF_1RB1LE_0RA0LD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_11786_02 : ~halts (TM_from_str "1RB1RE_1LC1RD_---1LA_0RG1RB_1LC0LF_1RB1LE_0RA0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_11786_03 : ~halts (TM_from_str "1RB1RE_1LC1RD_---1LA_0RG1RB_1LC0LF_1RB1LE_1LD0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_11786_04 : ~halts (TM_from_str "1RB1RE_1LC1RD_---1LA_0RG1RB_1LC0LF_1RE1LE_0LA0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_11786_05 : ~halts (TM_from_str "1RB1RE_1LC1RD_---1LA_0RG1RB_1LC0LF_1RE1LE_0LF0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_11786_06 : ~halts (TM_from_str "1RB1RE_1LC1RD_---1LA_0RG1RB_1LC0LF_1RE1LE_0RA0LD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_11786_07 : ~halts (TM_from_str "1RB1RE_1LC1RD_---1LA_0RG1RB_1LC0LF_1RE1LE_0RA0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_11786_08 : ~halts (TM_from_str "1RB1RE_1LC1RD_---1LA_0RG1RB_1LC0LF_1RE1LE_1LD0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_11786_09 : ~halts (TM_from_str "1RB1RE_1LC1RD_---1LA_0RG1RB_1LC0LF_1RG1LE_0LA0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001111 d1=111111 d1a=11 *)
Lemma sbc7_11786_10 : ~halts (TM_from_str "1RB1RE_1LC1RD_0LD0LD_1LE0LF_1RA0RE_0LG0RF_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100111 d1=111111 d1a=111 *)
Lemma sbc7_11786_11 : ~halts (TM_from_str "1RB1RE_1LC1RD_0LD0LD_1LE0LF_1RA0RG_0LB0RF_---0RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C A B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;1;1;1] [1;1;1;1;1;1] [1;0;0;1;0;0] [1;1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_11786_12 : ~halts (TM_from_str "1RB1RE_1LC1RD_0LD0LD_1LE0RF_1LA0LB_1RG0LA_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LD_0RD0RD_1RE0LF_1RA0RB_1LG0RA_---0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_11786_13 : ~halts (TM_from_str "1RB1RE_1LC1RD_0LD0LD_1LE0RF_1LA0LB_1RG1LC_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1LD_0RD0RD_1RE0LF_1RA0RB_1LG1RC_---0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_11786_14 : ~halts (TM_from_str "1RB1RE_1LC1RD_0LD0RD_0LE0LB_1RF1LC_0RG---_0RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.
