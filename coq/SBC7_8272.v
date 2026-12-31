(* SBC7_8272.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 8272) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8272_00 : ~halts (TM_from_str "1RB1LD_1LC1RB_0LE1RD_0RF0RB_---1LD_0LG1LF_1LA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC1LB_0RE1LD_0LF0LB_---1RD_0RG1RF_1RA0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8272_01 : ~halts (TM_from_str "1RB1LD_1LC1RB_0LE1RD_1LE0RB_---1LF_0LG0LG_1LA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC1LB_0RE1LD_1RE0LB_---1RF_0RG0RG_1RA0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_8272_02 : ~halts (TM_from_str "1RB1LD_1LC1RB_0LE1RD_1LE0RB_---1LF_0LG0RB_1LA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC1LB_0RE1LD_1RE0LB_---1RF_0RG0LB_1RA0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8272_03 : ~halts (TM_from_str "1RB1LD_1LC1RB_0LE1RD_1LE0RB_---1LF_0LG1RA_1LA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC1LB_0RE1LD_1RE0LB_---1RF_0RG1LA_1RA0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8272_04 : ~halts (TM_from_str "1RB1LD_1LC1RB_0LE1RD_1LE0RB_---1LF_1RE0LG_1LA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC1LB_0RE1LD_1RE0LB_---1RF_1LE0RG_1RA0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=011 d1=111 d1a=1 *)
Lemma sbc7_8272_05 : ~halts (TM_from_str "1RB1LD_1LC1RB_0RE1LA_0RB0LC_0LF0RG_0LG---_1RD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC1LB_0LE1RA_0LB0RC_0RF0LG_0RG---_1LD0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C A (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;1;1] [1;1;1] [1;1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_8272_06 : ~halts (TM_from_str "1RB1LD_1LC1RB_1LE1LA_---1LE_0LF0LC_1LG0RG_1RF1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC1LB_1RE1RA_---1RE_0RF0RC_1RG0LG_1LF1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B C A (@nil Sym) (@nil Sym) [1;1;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;1;1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=011 d1=111 d1a=1 *)
Lemma sbc7_8272_07 : ~halts (TM_from_str "1RB1LD_1LC1RB_1LE1LA_0RG0LC_1RF0LG_---0RA_1LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC1LB_1RE1RA_0LG0RC_1LF0RG_---0LA_1RC0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C A (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;1;1] [1;1;1] [1;1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_8272_08 : ~halts (TM_from_str "1RB1LD_1LC1RB_1LE1RD_0LA0RB_1RD1LF_0LE0LG_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC1LB_1RE1LD_0RA0LB_1LD1RF_0RE0RG_---0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B F E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100001 d1=101101 d1a=1011 *)
Lemma sbc7_8272_09 : ~halts (TM_from_str "1RB1LD_1LC1RB_1LF0RD_0LF0RE_0RB1LE_0LG---_1LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC1LB_1RF0LD_0RF0LE_0LB1RE_0RG---_1RA0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B A G (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;0;0;1] [1;0;1;1;0;1] [1;0;0;1;0;0] [1;0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_8272_10 : ~halts (TM_from_str "1RB1LD_1LC1RB_1LF0RD_0LF0RE_0RB1RB_0LG---_1LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC1LB_1RF0LD_0RF0LE_0LB1LB_0RG---_1RA0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E F D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8272_11 : ~halts (TM_from_str "1RB1LD_1LC1RB_1RD1RD_0LG0RE_1LF0RB_0LA---_0RE0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC1LB_1LD1LD_0RG0LE_1RF0LB_0RA---_0LE0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_8272_12 : ~halts (TM_from_str "1RB1LD_1LC1RB_1RE0LD_0LB1RG_1RA0RF_0RE---_0RC0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_8272_13 : ~halts (TM_from_str "1RB1LD_1LC1RB_1RF1LA_---1LE_0LF0LC_0LG0RC_0LB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC1LB_1LF1RA_---1RE_0RF0RC_0RG0LC_0RB1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B C A (@nil Sym) (@nil Sym) [1;1;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;1;1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_8272_14 : ~halts (TM_from_str "1RB1LD_1LC1RB_1RF1LA_---1LE_0LF0LC_0LG0RC_0RB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC1LB_1LF1RA_---1RE_0RF0RC_0RG0LC_0LB1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B C A (@nil Sym) (@nil Sym) [1;1;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;1;1;1] [1] [1] 15000%N. Qed.
