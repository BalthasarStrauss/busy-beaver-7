(* SBC7_2366.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2366) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2366_00 : ~halts (TM_from_str "1RB0LC_1RC0RE_1RD0RA_0LE---_0RC1LF_1RC1LG_0RA0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2366_01 : ~halts (TM_from_str "1RB0LC_1RC0RE_1RD0RA_0LE---_0RC1LF_1RC1LG_0RA1LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2366_02 : ~halts (TM_from_str "1RB0LC_1RC0RE_1RD0RA_0LE---_0RC1LF_1RC1LG_0RA1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2366_03 : ~halts (TM_from_str "1RB0LC_1RC0RE_1RD0RA_0LE---_0RC1LF_1RC1LG_0RG0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2366_04 : ~halts (TM_from_str "1RB0LC_1RC0RE_1RD0RA_0LE0LE_0RC1LF_0LG0LA_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G A E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2366_05 : ~halts (TM_from_str "1RB0LC_1RC0RE_1RD0RA_0LE1LC_0RC1LF_0LG0LA_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G A E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_2366_06 : ~halts (TM_from_str "1RB0LC_1RC0RE_1RD0RF_0LE0RG_0RB0LF_1LA1RF_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_2366_07 : ~halts (TM_from_str "1RB0LC_1RC0RE_1RD0RF_0LE0RG_0RB0LF_1LA1RF_1LF---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_2366_08 : ~halts (TM_from_str "1RB0LC_1RC0RE_1RD0RF_0LE1LC_0RB0LF_1LA1RG_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_2366_09 : ~halts (TM_from_str "1RB0LC_1RC0RE_1RD0RF_0LE1RG_0RB0LF_1LA1RF_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2366_10 : ~halts (TM_from_str "1RB0LC_1RC0RE_1RD1LG_0LE---_0RG1LF_1RG1LB_0LC0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_2366_11 : ~halts (TM_from_str "1RB0LC_1RC0RE_1RD1RB_0RE0RA_1LF0LE_1LC0LG_---1LB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_2366_12 : ~halts (TM_from_str "1RB0LC_1RC0RE_1RD1RB_1LC0RA_1LF0LE_1LC0LG_---1LB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1000 d1a=- *)
Lemma sbc7_2366_13 : ~halts (TM_from_str "1RB0LC_1RC0RF_0LD---_1LE1LD_1RB0LB_1RG0RA_0RA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0LF_0RD---_1RE1RD_1LB0RB_1LG0LA_0LA0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1000 d1a=- *)
Lemma sbc7_2366_14 : ~halts (TM_from_str "1RB0LC_1RC0RF_0LD---_1LE1LD_1RB0LB_1RG0RA_0RE0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0LF_0RD---_1RE1RD_1LB0RB_1LG0LA_0LE0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.
