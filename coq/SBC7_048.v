(* SBC7_048.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 48) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_048_00 : ~halts (TM_from_str "1RB---_0LC0RE_1RE0LD_1LC1RB_1RF1LD_1LC0RG_0RB1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_048_01 : ~halts (TM_from_str "1RB---_0LC0RF_0LF0RD_0RE0LB_1LC1RD_1LG1LE_0LA0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LF_0RF0LD_0LE0RB_1RC1LD_1RG1RE_0RA0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1100 d1a=1 *)
Lemma sbc7_048_02 : ~halts (TM_from_str "1RB---_0LC0RF_0RA1RD_1LE0LB_1RB0LD_1RG1RA_0LF1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;0;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1100 d1a=1 *)
Lemma sbc7_048_03 : ~halts (TM_from_str "1RB---_0LC0RF_0RA1RD_1LE0LB_1RB0LD_1RG1RE_0LF1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;0;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_048_04 : ~halts (TM_from_str "1RB---_0LC0RF_0RF0LD_0LE---_1RC1LB_1LD0RG_1LA1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LF_0LF0RD_0RE---_1LC1RB_1RD0LG_1RA1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1100 d1a=1 *)
Lemma sbc7_048_05 : ~halts (TM_from_str "1RB---_0LC0RF_0RG1RD_1LE0LB_1RB0LD_1RG1RA_1RB1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;0;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000001 d1=001001 d1a=001 *)
Lemma sbc7_048_06 : ~halts (TM_from_str "1RB---_0LC0RF_1LD0LC_0RE0LG_1LB1LA_1RD0RA_1RA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LF_1RD0RC_0LE0RG_1RB1RA_1LD0LA_1LA0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F C B (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;0;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] [0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_048_07 : ~halts (TM_from_str "1RB---_0LC0RF_1RD1LB_0RE0RD_1LB1RF_1RG0LA_1RC1LD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_048_08 : ~halts (TM_from_str "1RB---_0LC0RF_1RD1LC_1RF1LE_0RA0LC_1RE1RG_0RF0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C G F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_048_09 : ~halts (TM_from_str "1RB---_0LC0RF_1RE1LD_1LB0LF_0RD1LG_0RC0LG_0LB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LF_1LE1RD_1RB0RF_0LD1RG_0LC0RG_0RB1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_048_10 : ~halts (TM_from_str "1RB---_0LC0RF_1RF0LD_0RE1RD_1LB1RG_0RE1LB_0RB1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_048_11 : ~halts (TM_from_str "1RB---_0LC0RF_1RF0RD_0LE1RC_1LB1RG_0RE0LA_0RB0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_048_12 : ~halts (TM_from_str "1RB---_0LC0RG_0LC0RD_1RE1LF_0RF0RB_1LG0LA_0LD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LG_0RC0LD_1LE1RF_0LF0LB_1RG0RA_0RD0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;0;1;1] [0;1;0;1] [1;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_048_13 : ~halts (TM_from_str "1RB---_0LC0RG_0LG0RD_1RE0LB_0RF0LB_1LC0LA_1RE1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LG_0RG0LD_1LE0RB_0LF0RB_1RC0RA_1LE1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E G C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_048_14 : ~halts (TM_from_str "1RB---_0LC0RG_0RG1RD_1LE1RC_1RF0LD_0LD0RA_0RF0LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
