(* SBC7_12317.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12317) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_12317_00 : ~halts (TM_from_str "1RB1RG_0RC1LG_1RD0LD_0LE0RA_1LF0LE_1RD1LD_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC1RG_1LD0RD_0RE0LA_1RF0RE_1LD1RD_---0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011100 d1=011101 d1a=- *)
Lemma sbc7_12317_01 : ~halts (TM_from_str "1RB1RG_0RC1LG_1RD0RB_1LE1RA_---0LF_0LA0LD_0LB0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G C D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;1;0;0] [0;1;1;1;0;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12317_02 : ~halts (TM_from_str "1RB1RG_0RC1LG_1RD1LA_0RE---_1LF1RG_0LC0RD_0RF0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011110 d1=011010 d1a=- *)
Lemma sbc7_12317_03 : ~halts (TM_from_str "1RB1RG_0RC1RA_0LD0RB_0LE0LF_1RF1LB_1LC1LC_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C C B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;1;1;0] [0;1;1;0;1;0] [1;0;0;1;0;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001111 d1=001101 d1a=- *)
Lemma sbc7_12317_04 : ~halts (TM_from_str "1RB1RG_0RC1RA_1LD0RE_0LE1RA_1RA0LF_0RE0LC_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;1] [0;0;1;1;0;1] [0;0;1;0;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001111 d1=001101 d1a=- *)
Lemma sbc7_12317_05 : ~halts (TM_from_str "1RB1RG_0RC1RA_1LD0RE_0LE1RA_1RA0LF_1LB0LC_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;1] [0;0;1;1;0;1] [0;0;1;0;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110000 d1=110010 d1a=11001 *)
Lemma sbc7_12317_06 : ~halts (TM_from_str "1RB1RG_0RC1RA_1RD0RB_1LE1LC_---0LF_0LA1LG_0LF1RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;0;0;0;0] [1;1;0;0;1;0] [0;1;0;0;1;0] [1;1;0;0;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12317_07 : ~halts (TM_from_str "1RB1RG_0RC1RB_0LD---_0LE0RF_1RF1LD_0RA0LA_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12317_08 : ~halts (TM_from_str "1RB1RG_0RC1RB_0LD---_0LE0RF_1RF1LD_0RA0LA_1LA0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_12317_09 : ~halts (TM_from_str "1RB1RG_0RC1RB_0LD0RA_1RC1RE_1LD0LF_1LG0RF_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_12317_10 : ~halts (TM_from_str "1RB1RG_0RC1RB_1LC1LD_0LE0LF_1LA0RA_1LD0LA_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC1LB_1RC1RD_0RE0RF_1RA0LA_1RD0RA_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B D A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12317_11 : ~halts (TM_from_str "1RB1RG_0RC1RB_1LD---_0RE0LA_0RA0LF_0LG0RD_1RE1LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_12317_12 : ~halts (TM_from_str "1RB1RG_0RC1RB_1LD0RA_0LE---_0RA1LF_1RF0LG_0RC1LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_12317_13 : ~halts (TM_from_str "1RB1RG_0RC1RB_1LD0RA_0LE0RC_0LF0LD_1RF1RB_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_12317_14 : ~halts (TM_from_str "1RB1RG_0RC1RB_1LD0RA_0LE1LA_1RC0LF_0LB0RC_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [0;0] 15000%N. Qed.
