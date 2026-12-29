(* SBC7_4764.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4764) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_4764_00 : ~halts (TM_from_str "1RB0RA_1LC0RD_1RA0LD_1RA1RE_0LF0LG_0RE1LF_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;0;1;1] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_4764_01 : ~halts (TM_from_str "1RB0RA_1LC0RD_1RB0LD_1RA1LE_0RE0LF_0LG---_0RC1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [1;1;0;1] [0;1;0;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_4764_02 : ~halts (TM_from_str "1RB0RA_1LC0RD_1RF0LD_1LE0RG_1RA1LF_0RC0LF_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_4764_03 : ~halts (TM_from_str "1RB0RA_1LC0RD_1RF0LD_1LE1RG_1RA1LF_0RC0LF_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_4764_04 : ~halts (TM_from_str "1RB0RA_1LC0RD_1RF0LD_1LE1RG_1RA1LF_0RC0LF_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_4764_05 : ~halts (TM_from_str "1RB0RA_1LC0RD_1RF0LD_1RA0LE_1LC0LG_1LD0LA_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [1;1;0;1] [0;1;0;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1010 d1=1011 d1a=1011 *)
Lemma sbc7_4764_06 : ~halts (TM_from_str "1RB0RA_1LC0RD_1RF0LD_1RA0RE_0LF---_1LG0LA_0RG0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;0;1;1] [1;0;1;0] [1;0;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_4764_07 : ~halts (TM_from_str "1RB0RA_1LC0RD_1RF0LD_1RA0RE_0LF---_1LG0RA_0RG0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_4764_08 : ~halts (TM_from_str "1RB0RA_1LC0RD_1RF0LD_1RA1LE_0RE0LF_0LG---_0RC1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [1;1;0;1] [0;1;0;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=1101 d1a=1011 *)
Lemma sbc7_4764_09 : ~halts (TM_from_str "1RB0RA_1LC0RD_1RG0LD_1RA1LE_0RE0LF_0LG---_0RC1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [1;1;0;1] [0;1;0;1] [1;0;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_4764_10 : ~halts (TM_from_str "1RB0RA_1LC0RD_1RG0LD_1RA1LE_0RE0LF_0RG---_0LB0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [1;1;0;1] [0;1;0;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1010 d1=1110 d1a=11 *)
Lemma sbc7_4764_11 : ~halts (TM_from_str "1RB0RA_1LC0RD_1RG0LD_1RA1LE_0RE0LF_0RG---_0LB1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] [1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_4764_12 : ~halts (TM_from_str "1RB0RA_1LC0RE_---0LD_1LE0LC_1LF1LF_1RA0LG_1LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LE_---0RD_1RE0RC_1RF1RF_1LA0RG_1RD0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_4764_13 : ~halts (TM_from_str "1RB0RA_1LC0RE_---0LD_1LE0LC_1LF1LF_1RA0LG_1LD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LE_---0RD_1RE0RC_1RF1RF_1LA0RG_1RD0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_4764_14 : ~halts (TM_from_str "1RB0RA_1LC0RE_---0LD_1LE0LC_1LF1LF_1RG0LG_1LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LE_---0RD_1RE0RC_1RF1RF_1LG0RG_1RD0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.
