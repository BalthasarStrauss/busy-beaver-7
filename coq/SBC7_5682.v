(* SBC7_5682.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5682) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=101100 d1=101101 d1a=- *)
Lemma sbc7_5682_00 : ~halts (TM_from_str "1RB0RD_1RC0RA_1LD1LF_1RA0LE_0LF0LC_1LB1RG_---0RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E B A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;0;0] [1;0;1;1;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_5682_01 : ~halts (TM_from_str "1RB0RD_1RC0RA_1RD0LE_0LC0LG_0LF1LE_1RF1RB_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5682_02 : ~halts (TM_from_str "1RB0RD_1RC0RA_1RD0LE_0LC1RB_---1LF_0LG1LF_1RC1RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F D A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5682_03 : ~halts (TM_from_str "1RB0RD_1RC0RA_1RD0LE_0LC1RB_---1LF_0LG1LF_1RC1RG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F D A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_5682_04 : ~halts (TM_from_str "1RB0RD_1RC0RA_1RD0LE_0LC1RB_---1LF_0LG1LF_1RG1RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5682_05 : ~halts (TM_from_str "1RB0RD_1RC0RA_1RD0LF_0LE1RB_---0LF_0LG1LF_1RC1RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F D A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5682_06 : ~halts (TM_from_str "1RB0RD_1RC0RA_1RD0LF_0LE1RB_---0LF_0LG1LF_1RC1RG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F D A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_5682_07 : ~halts (TM_from_str "1RB0RD_1RC0RA_1RD0LF_0LE1RB_---0LF_0LG1LF_1RG1RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110100 d1=001100 d1a=001 *)
Lemma sbc7_5682_08 : ~halts (TM_from_str "1RB0RD_1RC0RB_0RD0RG_1LE0RF_1LF---_1LG0LD_1LA1RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F B C (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;1;0;1;0;0] [0;0;1;1;0;0] [1;1;0;1;1;0] [0;0;1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_5682_09 : ~halts (TM_from_str "1RB0RD_1RC0RB_1LA0RA_0LE1LD_1RB1LF_0RF0LG_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G A B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001 d1=011 d1a=01 *)
Lemma sbc7_5682_10 : ~halts (TM_from_str "1RB0RD_1RC0RB_1LA0RB_1LF1LE_0LD---_1LG0LE_1LC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC0LB_1RA0LB_1RF1RE_0RD---_1RG0RE_1RC0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B D E (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;0;1] [0;1;1] [0;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_5682_11 : ~halts (TM_from_str "1RB0RD_1RC0RB_1LA0RE_0LE1LD_1RB1LF_0RF0LG_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G E B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_5682_12 : ~halts (TM_from_str "1RB0RD_1RC0RB_1LA0RF_1LA1LE_0LF---_1RB1LG_0RG0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_5682_13 : ~halts (TM_from_str "1RB0RD_1RC0RB_1LA1RE_---1LE_0LF0RA_1LG1RF_0RF0LC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C B A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5682_14 : ~halts (TM_from_str "1RB0RD_1RC0RB_1LD0LG_0LA0LE_1LC1LF_1LA---_0LD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC0LB_1RD0RG_0RA0RE_1RC1RF_1RA---_0RD0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.
