(* SBC7_4492.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4492) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4492_00 : ~halts (TM_from_str "1RB0LG_1LC1RB_0RE0RD_0RB1RC_1RF0LG_0LE---_1LA1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_4492_01 : ~halts (TM_from_str "1RB0LG_1LC1RB_0RE1LD_0LC0RG_1LF0LD_1LA---_1LF0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1LB_0LE1RD_0RC0LG_1RF0RD_1RA---_1RF0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A C (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;1;0;0] [1;1;1;1] [1;1;1;1] [1;1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_4492_02 : ~halts (TM_from_str "1RB0LG_1LC1RB_0RE1LD_1LE0RF_1LA0LD_---0RB_0RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1LB_0LE1RD_1RE0LF_1RA0RD_---0LB_0LB0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A C (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;1;0;0] [1;1;1;1] [1;1;1;1] [1;1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_4492_03 : ~halts (TM_from_str "1RB0LG_1LC1RB_1LE1RD_0LA0RB_---1LF_0LG0LC_1LD1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1LB_1RE1LD_0RA0LB_---1RF_0RG0RC_1RD1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_4492_04 : ~halts (TM_from_str "1RB0LG_1LC1RB_1RB1LD_1LE0LC_1LF1RA_1RE0LA_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1LB_1LB1RD_1RE0RC_1RF1LA_1LE0RA_---0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B D C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_4492_05 : ~halts (TM_from_str "1RB0LG_1LC1RB_1RB1LD_1LE0LC_1LF1RA_1RE1LA_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1LB_1LB1RD_1RE0RC_1RF1LA_1LE1RA_---0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B C D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_4492_06 : ~halts (TM_from_str "1RB0LG_1LC1RC_0RA0LD_0RE1RD_0LF0RB_1LA---_1LE0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_4492_07 : ~halts (TM_from_str "1RB0LG_1LC1RC_0RA0RD_0LC1LE_0LF0RB_1LA---_1LE0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_4492_08 : ~halts (TM_from_str "1RB0LG_1LC1RC_0RA0RD_0LF1LE_0LF0RB_1LA---_1LE0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_4492_09 : ~halts (TM_from_str "1RB0LG_1LC1RC_0RA0RD_0RG1LE_0LF0RB_1LA---_1LE0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_4492_10 : ~halts (TM_from_str "1RB0LG_1LC1RC_0RA0RD_1RB1LE_0LF0RB_1LA---_1LE0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010011 d1=011011 d1a=011 *)
Lemma sbc7_4492_11 : ~halts (TM_from_str "1RB0LG_1LC1RC_0RA1LD_0LC1LE_0LA0LF_1RC---_0RA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1LC_0LA1RD_0RC1RE_0RA0RF_1LC---_0LA1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C C A (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010011 d1=011011 d1a=011 *)
Lemma sbc7_4492_12 : ~halts (TM_from_str "1RB0LG_1LC1RC_0RA1LD_0LC1LE_0LA0LF_1RG---_0RA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1LC_0LA1RD_0RC1RE_0RA0RF_1LG---_0LA1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C C A (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_4492_13 : ~halts (TM_from_str "1RB0LG_1LC1RC_0RD0LD_0LE0LA_1RF0LA_0RG---_0RB0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D G D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_4492_14 : ~halts (TM_from_str "1RB0LG_1LC1RC_0RE0LD_1LE1LC_1RF0RA_1LC1RA_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.
