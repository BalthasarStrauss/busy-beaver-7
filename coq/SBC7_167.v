(* SBC7_167.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 167) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_167_00 : ~halts (TM_from_str "1RB---_0LC---_0RD0LC_1LE1RG_0LF0RC_1RC0LC_0RE1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_167_01 : ~halts (TM_from_str "1RB---_0LC---_0RD0LD_1LE1RG_0LF0RC_1RC1LE_0RE0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_167_02 : ~halts (TM_from_str "1RB---_0LC---_0RF0LD_0LE0RG_1RC1LF_1LD1LG_1RC0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC---_0LF0RD_0RE0LG_1LC1RF_1RD1RG_1LC0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_167_03 : ~halts (TM_from_str "1RB---_0LC---_1RD0LD_0RE0LD_1LF1RG_0LC0RD_0RF1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_167_04 : ~halts (TM_from_str "1RB---_0LC---_1RD0LD_0RE0LF_1LB1RC_0RA0RG_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_167_05 : ~halts (TM_from_str "1RB---_0LC---_1RD0LD_0RE1RG_1LB1RF_0RG1RA_0LC0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_167_06 : ~halts (TM_from_str "1RB---_0LC---_1RE1LD_0LC0RE_0RF0LA_1LB1RG_0RD1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_167_07 : ~halts (TM_from_str "1RB---_0LC---_1RE1LD_0LC0RE_0RF0LA_1LD1RG_0RD0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_167_08 : ~halts (TM_from_str "1RB---_0LC0LA_---0LD_1RE1LF_0RF0LB_1LG0RG_0LD1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RA_---0RD_1LE1RF_0LF0RB_1RG0LG_0RD1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F F A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_167_09 : ~halts (TM_from_str "1RB---_0LC0LA_0LC0RD_1RE1LF_0RF0RB_1LG0LA_0LD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RA_0RC0LD_1LE1RF_0LF0LB_1RG0RA_0RD0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [0;1;1;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_167_10 : ~halts (TM_from_str "1RB---_0LC0LA_0LE0LD_1RC1LG_0LD1RF_0RG0LB_1LE0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RA_0RE0RD_1LC1RG_0RD1LF_0LG0RB_1RE0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G G A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_167_11 : ~halts (TM_from_str "1RB---_0LC0LA_0LE0RD_0RE0LB_1RF1LG_0RG0LB_1LC1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RA_0RE0LD_0LE0RB_1LF1RG_0LG0RB_1RC1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_167_12 : ~halts (TM_from_str "1RB---_0LC0LA_0LE1LD_0LE1RF_1RF1LG_0RG1LB_1LC0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RA_0RE1RD_0RE1LF_1LF1RG_0LG1RB_1RC0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_167_13 : ~halts (TM_from_str "1RB---_0LC0LA_0LF0RD_0RE0LB_1LC1RG_1RG1LE_0RE1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RA_0RF0LD_0LE0RB_1RC1LG_1LG1RE_0LE1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_167_14 : ~halts (TM_from_str "1RB---_0LC0LA_0LF0RD_0RE1LB_1LF1RD_0LG0RC_1RD1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0RA_0RF0LD_0LE1RB_1RF1LD_0RG0LC_1LD1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
