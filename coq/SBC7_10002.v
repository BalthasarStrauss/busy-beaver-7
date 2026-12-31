(* SBC7_10002.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10002) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=11 *)
Lemma sbc7_10002_00 : ~halts (TM_from_str "1RB1LF_1LC0RD_1LF0LD_1RE1LG_0LA0RB_1RE0LB_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LD_1RF0RD_1LE1RG_0RA0LB_1LE0RB_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] [1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_10002_01 : ~halts (TM_from_str "1RB1LF_1LC0RD_1RA0LD_1RA1LE_0RF0LB_---1RG_0LE0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=11 *)
Lemma sbc7_10002_02 : ~halts (TM_from_str "1RB1LF_1LC0RD_1RA0LD_1RE1LA_0LF0RB_---1LG_1RE0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LD_1LA0RD_1LE1RA_0RF0LB_---1RG_1LE0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E G C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] [1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010 d1=110 d1a=1 *)
Lemma sbc7_10002_03 : ~halts (TM_from_str "1RB1LF_1LC0RD_1RD1LA_---1RE_1RF0RB_1RG0LA_1LF1LC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0] [1;1;0] [1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_10002_04 : ~halts (TM_from_str "1RB1LF_1LC0RD_1RE1LA_0LA0RC_0LC0RD_1LG---_0LD0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LD_1LE1RA_0RA0LC_0RC0LD_1RG---_0RD0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_10002_05 : ~halts (TM_from_str "1RB1LF_1LC0RD_1RF0LD_1RA0LE_1LC1RB_---0LG_1RG0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_10002_06 : ~halts (TM_from_str "1RB1LF_1LC0RD_1RF0LD_1RA0LE_1LC1RE_---0LG_1RG0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_10002_07 : ~halts (TM_from_str "1RB1LF_1LC0RD_1RG0LD_1RA1LE_0RF0LB_---1RG_0LE0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011001 d1=001001 d1a=001 *)
Lemma sbc7_10002_08 : ~halts (TM_from_str "1RB1LF_1LC0RE_---0LD_1LE1RE_1LF0LB_1RG1RB_0RA0RG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D G A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] [0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_10002_09 : ~halts (TM_from_str "1RB1LF_1LC0RE_---1LD_1LA1LB_1RD1RB_0LG0LD_1LA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LE_---1RD_1RA1RB_1LD1LB_0RG0RD_1RA1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=1111 d1a=1 *)
Lemma sbc7_10002_10 : ~halts (TM_from_str "1RB1LF_1LC0RE_---1LD_1LA1LB_1RD1RB_0LG0LD_1LA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LE_---1RD_1RA1RB_1LD1LB_0RG0RD_1RA1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [1;1;1;1] [1;0;1;0] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_10002_11 : ~halts (TM_from_str "1RB1LF_1LC0RE_---1LD_1LA1LB_1RD1RB_0LG0RE_1LA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LE_---1RD_1RA1RB_1LD1LB_0RG0LE_1RA1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_10002_12 : ~halts (TM_from_str "1RB1LF_1LC0RE_---1LD_1LA1LB_1RD1RB_0LG1RD_1LA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LE_---1RD_1RA1RB_1LD1LB_0RG1LD_1RA1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10002_13 : ~halts (TM_from_str "1RB1LF_1LC0RE_0LA0RD_0RB1LA_1RC1RG_0RF0LG_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 6%nat A B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_10002_14 : ~halts (TM_from_str "1RB1LF_1LC0RE_0LA1LD_1LA1LD_0RC1RB_0LC0LG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LE_0RA1RD_1RA1RD_0LC1LB_0RC0RG_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.
