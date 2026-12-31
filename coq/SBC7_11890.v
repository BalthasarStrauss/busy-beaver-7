(* SBC7_11890.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11890) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_11890_00 : ~halts (TM_from_str "1RB1RF_0LC0RA_0RF0LD_0LE---_1RC1LB_1LG0RG_0LE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC0LA_0LF0RD_0RE---_1LC1RB_1RG0LG_0RE0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11890_01 : ~halts (TM_from_str "1RB1RF_0LC0RA_0RG0LD_0LE---_1RF1LB_0RG1LB_1LD1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC0LA_0LG0RD_0RE---_1LF1RB_0LG1RB_1RD1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11890_02 : ~halts (TM_from_str "1RB1RF_0LC0RA_0RG0LD_0LE---_1RF1LB_0RG1LB_1LD1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC0LA_0LG0RD_0RE---_1LF1RB_0LG1RB_1RD1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11890_03 : ~halts (TM_from_str "1RB1RF_0LC0RA_0RG0LD_0LE---_1RF1LB_0RG1RD_1LD1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC0LA_0LG0RD_0RE---_1LF1RB_0LG1LD_1RD1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11890_04 : ~halts (TM_from_str "1RB1RF_0LC0RA_1LE0LD_0LE---_1RF1LB_0RG0RF_1LD1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC0LA_1RE0RD_0RE---_1LF1RB_0LG0LF_1RD1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_11890_05 : ~halts (TM_from_str "1RB1RF_0LC0RA_1LE1LD_0LE---_1RF1LB_1LE0RG_0RA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC0LA_1RE1RD_0RE---_1LF1RB_1RE0LG_0LA1LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_11890_06 : ~halts (TM_from_str "1RB1RF_0LC0RA_1RD0LD_0RE1LB_1LB1RC_0LG---_---0RD") c0.
Proof. solve_sbc7_vm 5000%N 6%nat C C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_11890_07 : ~halts (TM_from_str "1RB1RF_0LC0RA_1RD0LD_0RE1LB_1LB1RC_0LG---_0RD0RF") c0.
Proof. solve_sbc7_vm 5000%N 6%nat C C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_11890_08 : ~halts (TM_from_str "1RB1RF_0LC0RA_1RD0LD_0RE1LB_1LB1RC_0RG---_1RA0RD") c0.
Proof. solve_sbc7_vm 5000%N 6%nat C D C (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [0;0;1;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_11890_09 : ~halts (TM_from_str "1RB1RF_0LC0RA_1RD0LD_0RE1LB_1LB1RC_1LF0RG_---0RE") c0.
Proof. solve_sbc7_vm 5000%N 6%nat C C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11890_10 : ~halts (TM_from_str "1RB1RF_0LC0RA_1RD1LB_0RE0LF_1LB1RC_0LD0RG_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_11890_11 : ~halts (TM_from_str "1RB1RF_0LC0RB_0RF1LD_0LE1LF_1LB0LC_0RG---_1LD1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_11890_12 : ~halts (TM_from_str "1RB1RF_0LC0RB_0RF1LD_0LE1RA_1LB0LC_0RG---_1LD1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_11890_13 : ~halts (TM_from_str "1RB1RF_0LC0RB_1RE1LD_0LE0RA_0RF0LG_1LB0RB_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC0LB_1LE1RD_0RE0LA_0LF0RG_1RB0LB_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_11890_14 : ~halts (TM_from_str "1RB1RF_0LC0RB_1RG1LD_1LE---_0LF1LB_1LB1LG_0RA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC0LB_1LG1RD_1RE---_0RF1RB_1RB1RG_0LA0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.
