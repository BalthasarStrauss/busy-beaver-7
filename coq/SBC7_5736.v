(* SBC7_5736.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5736) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_5736_00 : ~halts (TM_from_str "1RB0RE_0LC0LF_1RD1LB_0RE0RG_1LB1RC_0RA0LF_1LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;0;1] [1;0;1;0] [1;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_5736_01 : ~halts (TM_from_str "1RB0RE_0LC0LF_1RD1LB_0RE0RG_1LB1RC_0RA1LB_1LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [0;1;1;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_5736_02 : ~halts (TM_from_str "1RB0RE_0LC0LF_1RD1LB_0RE0RG_1LB1RC_0RA1RB_1LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;0;1] [1;0;1;0] [1;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001000 d1=011000 d1a=01 *)
Lemma sbc7_5736_03 : ~halts (TM_from_str "1RB0RE_0LC0LF_1RE1LD_0LB1LB_0RF---_0RG0LB_1RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B F G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;0;0;0] [0;1;1;0;0;0] [0;1;0;0;1;0] [0;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001010 d1=010010 d1a=- *)
Lemma sbc7_5736_04 : ~halts (TM_from_str "1RB0RE_0LC0LG_0LD1LB_0RE0LA_1RF---_0RA1RB_1RF1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC0RG_0RD1RB_0LE0RA_1LF---_0LA1LB_1LF1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat F D C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;0;1;0] [0;1;0;0;1;0] [1;0;0;1;0;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001010 d1=010010 d1a=- *)
Lemma sbc7_5736_05 : ~halts (TM_from_str "1RB0RE_0LC0LG_0LD1LB_1RD0LA_1RF---_0RA1RB_1RF1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC0RG_0RD1RB_1LD0RA_1LF---_0LA1LB_1LF1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat F D C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;0;1;0] [0;1;0;0;1;0] [1;0;0;1;0;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5736_06 : ~halts (TM_from_str "1RB0RE_0LC0LG_0LD1LC_1RD1RA_0RF0RD_0RA0RG_---1LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5736_07 : ~halts (TM_from_str "1RB0RE_0LC0LG_0LD1LC_1RD1RA_1RF0RD_0RB1RA_---0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5736_08 : ~halts (TM_from_str "1RB0RE_0LC0LG_0LD1LC_1RD1RA_1RF0RD_0RB1RA_---0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5736_09 : ~halts (TM_from_str "1RB0RE_0LC0LG_0LD1LC_1RD1RA_1RF0RD_0RB1RA_---1LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5736_10 : ~halts (TM_from_str "1RB0RE_0LC0LG_0LD1LC_1RD1RA_1RF0RD_0RB1RA_---1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5736_11 : ~halts (TM_from_str "1RB0RE_0LC0LG_0LD1LC_1RD1RA_1RF0RD_1LG1RA_---0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5736_12 : ~halts (TM_from_str "1RB0RE_0LC0LG_0LD1LC_1RE1RA_1RF0RF_0RB1RA_---0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5736_13 : ~halts (TM_from_str "1RB0RE_0LC0LG_0LD1LC_1RE1RA_1RF0RF_0RB1RA_---0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5736_14 : ~halts (TM_from_str "1RB0RE_0LC0LG_0LD1LC_1RE1RA_1RF0RF_0RB1RA_---1LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.
