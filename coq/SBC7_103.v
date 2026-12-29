(* SBC7_103.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 103) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_103_00 : ~halts (TM_from_str "1RB---_1LC0RG_1RF1LD_0RE1RB_0LB0LD_1LD0RA_0RF0LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_103_01 : ~halts (TM_from_str "1RB---_1LC0RG_1RF1LD_0RE1RB_0LC0LB_1LD0RA_0RF1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_103_02 : ~halts (TM_from_str "1RB---_1LC0RG_1RF1LD_0RE1RB_0LE0LB_1LD0RA_0RF1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_103_03 : ~halts (TM_from_str "1RB---_1LC0RG_1RF1LD_0RE1RB_0RF0LE_0LB0RA_0RF0LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_103_04 : ~halts (TM_from_str "1RB---_1LC0RG_1RF1LD_0RE1RB_1LC0LB_0LE0RA_0RF1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_103_05 : ~halts (TM_from_str "1RB---_1LC0RG_1RF1RD_0LG1LE_1LC0LE_0LC0RA_0RF1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_103_06 : ~halts (TM_from_str "1RB---_1LC0RG_1RF1RD_0RE1LD_0LC0LB_0RA1RA_0LF1RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D B E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_103_07 : ~halts (TM_from_str "1RB---_1LC0RG_1RF1RD_1RB1LE_1LC0LE_0LC0RD_0RF1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=100111 d1=111111 d1a=1111 *)
Lemma sbc7_103_08 : ~halts (TM_from_str "1RB---_1LC1LB_1LD1RB_1RE0LE_0LG1RF_0RA0RD_1LB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RB_1RD1LB_1LE0RE_0RG1LF_0LA0LD_1RB0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E B D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;1;1;1] [1;1;1;1;1;1] [1;0;0;1;0;0] [1;1;1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=100111 d1=111111 d1a=1111 *)
Lemma sbc7_103_09 : ~halts (TM_from_str "1RB---_1LC1LB_1LD1RB_1RE0LE_0LG1RF_1RA0RD_1LB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RB_1RD1LB_1LE0RE_0RG1LF_1LA0LD_1RB0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E B D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;1;1;1] [1;1;1;1;1;1] [1;0;0;1;0;0] [1;1;1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001 d1=111 d1a=11 *)
Lemma sbc7_103_10 : ~halts (TM_from_str "1RB---_1LC1LC_0LA1LD_0RE1LF_0RC1RE_0LB0LG_0RE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RC_0RA1RD_0LE1RF_0LC1LE_0RB0RG_0LE0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E D G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_103_11 : ~halts (TM_from_str "1RB---_1LC1LC_0LE0RD_1RE1RC_1LG0LF_1LB0RG_0LA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RC_0RE0LD_1LE1LC_1RG0RF_1RB0LG_0RA1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_103_12 : ~halts (TM_from_str "1RB---_1LC1LC_0RD1RC_1LD1LE_0LG0LF_1LE0LD_0LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RC_0LD1LC_1RD1RE_0RG0RF_1RE0RD_0RA0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_103_13 : ~halts (TM_from_str "1RB---_1LC1LC_1LD0LC_1RE0RG_0RB0RF_1RD1RA_0RE0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_103_14 : ~halts (TM_from_str "1RB---_1LC1LC_1LE1RD_0RA0RE_1RF0LG_1RG1RA_1LE0LC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G E A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.
