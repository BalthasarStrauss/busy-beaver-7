(* SBC7_5940.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5940) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0011 d1a=001 *)
Lemma sbc7_5940_00 : ~halts (TM_from_str "1RB0RE_1LC0RD_1LD0LC_1RA0LB_1RF0RD_1RD1RG_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LD_1RD0RC_1LA0RB_1LF0LD_1LD1LG_1RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;0;1;1] [0;1;0;1] [0;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=0110 d1a=01 *)
Lemma sbc7_5940_01 : ~halts (TM_from_str "1RB0RE_1LC0RD_1LD0LC_1RA0LB_1RF0RD_1RG1RB_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LD_1RD0RC_1LA0RB_1LF0LD_1LG1LB_---0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [0;1;1;0] [1;0;1;0] [0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=0110 d1a=01 *)
Lemma sbc7_5940_02 : ~halts (TM_from_str "1RB0RE_1LC0RD_1LD0LC_1RA0LB_1RF0RD_1RG1RB_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LD_1RD0RC_1LA0RB_1LF0LD_1LG1LB_---0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [0;1;1;0] [1;0;1;0] [0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=0110 d1a=01 *)
Lemma sbc7_5940_03 : ~halts (TM_from_str "1RB0RE_1LC0RD_1LD0LC_1RA0LB_1RF0RG_1RD1RB_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LD_1RD0RC_1LA0RB_1LF0LG_1LD1LB_1LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [0;1;1;0] [1;0;1;0] [0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=0110 d1a=01 *)
Lemma sbc7_5940_04 : ~halts (TM_from_str "1RB0RE_1LC0RD_1LD0LC_1RA0LB_1RF1RG_1RD1RB_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LD_1RD0RC_1LA0RB_1LF1LG_1LD1LB_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [0;1;1;0] [1;0;1;0] [0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_5940_05 : ~halts (TM_from_str "1RB0RE_1LC0RD_1LD0LD_1RA1LE_0LF0LG_0RA0RC_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;0;1;1] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_5940_06 : ~halts (TM_from_str "1RB0RE_1LC0RD_1LD1LC_1RA0LB_---1RF_0LB0RG_0LA1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LD_1RD1RC_1LA0RB_---1LF_0RB0LG_0RA1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_5940_07 : ~halts (TM_from_str "1RB0RE_1LC0RD_1LD1LC_1RA0LB_---1RF_0LB0RG_0LG1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LD_1RD1RC_1LA0RB_---1LF_0RB0LG_0RG1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_5940_08 : ~halts (TM_from_str "1RB0RE_1LC0RD_1LD1LC_1RA0LB_---1RF_0LB0RG_1LB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LD_1RD1RC_1LA0RB_---1LF_0RB0LG_1RB1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_5940_09 : ~halts (TM_from_str "1RB0RE_1LC0RD_1LD1LC_1RA0LB_---1RF_0LB1RG_1LC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LD_1RD1RC_1LA0RB_---1LF_0RB1LG_1RC0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_5940_10 : ~halts (TM_from_str "1RB0RE_1LC0RD_1LD1LC_1RA0LB_---1RF_0LB1RG_1LC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LD_1RD1RC_1LA0RB_---1LF_0RB1LG_1RC0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_5940_11 : ~halts (TM_from_str "1RB0RE_1LC0RD_1LD1LC_1RA0LB_---1RF_1LF0RG_0LA1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LD_1RD1RC_1LA0RB_---1LF_1RF0LG_0RA1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_5940_12 : ~halts (TM_from_str "1RB0RE_1LC0RD_1LD1LC_1RA0LB_---1RF_1LF0RG_0LG1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LD_1RD1RC_1LA0RB_---1LF_1RF0LG_0RG1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_5940_13 : ~halts (TM_from_str "1RB0RE_1LC0RD_1LD1LC_1RA0LB_---1RF_1LF0RG_1LB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LD_1RD1RC_1LA0RB_---1LF_1RF0LG_1RB1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_5940_14 : ~halts (TM_from_str "1RB0RE_1LC0RD_1LD1LC_1RA0LB_---1RF_1LF1RG_1LC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LD_1RD1RC_1LA0RB_---1LF_1RF1LG_1RC0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.
