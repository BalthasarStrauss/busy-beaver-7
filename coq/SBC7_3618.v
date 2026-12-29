(* SBC7_3618.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3618) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=011101 d1=011111 d1a=- *)
Lemma sbc7_3618_00 : ~halts (TM_from_str "1RB0LE_1LC1RF_0LE0LD_0RB0LG_1RD0LB_0RE0LB_---1LA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B E F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;0;1] [0;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011101 d1=011111 d1a=- *)
Lemma sbc7_3618_01 : ~halts (TM_from_str "1RB0LE_1LC1RF_0LE0LD_0RB0LG_1RD0LB_1LB0RE_---1LA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B E F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;0;1] [0;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=0000 d1=0010 d1a=1 *)
Lemma sbc7_3618_02 : ~halts (TM_from_str "1RB0LE_1LC1RF_0LE0LD_1RE0LC_1LD0RF_1RG---_1RA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1LF_0RE0RD_1LE0RC_1RD0LF_1LG---_1LA1LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat G C D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;0] [0;0;1;0] [1;1;1;1] [1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3618_03 : ~halts (TM_from_str "1RB0LE_1LC1RF_0LE0RD_0RB0LB_1RD1LC_0RC1RG_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3618_04 : ~halts (TM_from_str "1RB0LE_1LC1RF_0LE0RD_0RB0LD_1RD0LD_0RC1RG_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3618_05 : ~halts (TM_from_str "1RB0LE_1LC1RF_0LE0RD_0RB1RC_1RD0LD_0RC1RG_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3618_06 : ~halts (TM_from_str "1RB0LE_1LC1RF_0LE1RD_0RB0LA_1RD0LD_0RG---_1RE0RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_3618_07 : ~halts (TM_from_str "1RB0LE_1LC1RF_0LF1RD_---0LA_0RB0RC_1RG1LC_0RB0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [0;1;1;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3618_08 : ~halts (TM_from_str "1RB0LE_1LC1RF_0LF1RD_0RE0LA_0RB0LG_1RE1LC_---0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3618_09 : ~halts (TM_from_str "1RB0LE_1LC1RF_0LG0RD_---1LE_0RF0LC_0RB1LA_1RF1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1LF_0RG0LD_---1RE_0LF0RC_0LB1RA_1LF1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3618_10 : ~halts (TM_from_str "1RB0LE_1LC1RF_0LG1RD_1LA0LC_1LD0RA_0LE0RA_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1LF_0RG1LD_1RA0RC_1RD0LA_0RE0LA_---0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3618_11 : ~halts (TM_from_str "1RB0LE_1LC1RF_0LG1RD_1LA0LC_1LD0RA_0LE1RF_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1LF_0RG1LD_1RA0RC_1RD0LA_0RE1LF_---0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3618_12 : ~halts (TM_from_str "1RB0LE_1LC1RF_0LG1RD_1LA0LC_1LD0RA_0LF0RA_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1LF_0RG1LD_1RA0RC_1RD0LA_0RF0LA_---0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3618_13 : ~halts (TM_from_str "1RB0LE_1LC1RF_0LG1RD_1LA0LC_1LD1RF_0LF0RA_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1LF_0RG1LD_1RA0RC_1RD1LF_0RF0LA_---0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3618_14 : ~halts (TM_from_str "1RB0LE_1LC1RF_0RA0LD_1LE1LA_0LC0RG_0LF0RA_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1LF_0LA0RD_1RE1RA_0RC0LG_0RF0LA_---1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
