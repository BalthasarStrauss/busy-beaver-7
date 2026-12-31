(* SBC7_11052.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11052) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_11052_00 : ~halts (TM_from_str "1RB1RC_1LA0RA_1RG1RD_1LE1RC_0LF0LF_1RA1LD_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E B G (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;1;1;0] [1;1;0;1;1;0] [1;1;0;1;1;0] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_11052_01 : ~halts (TM_from_str "1RB1RC_1LA0RA_1RG1RD_1LE1RD_0LF0LF_1RA1LD_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A C (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_11052_02 : ~halts (TM_from_str "1RB1RC_1LA0RA_1RG1RD_1RE---_1LF1RE_0LG1LG_1LB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA0LA_1LG1LD_1LE---_1RF1LE_0RG1RG_1RB0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_11052_03 : ~halts (TM_from_str "1RB1RC_1LA0RC_0RD1RC_1LD1LE_1LB0LF_1LE1LG_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA0LC_0LD1LC_1RD1RE_1RB0RF_1RE1RG_---0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_11052_04 : ~halts (TM_from_str "1RB1RC_1LA0RC_0RD1RC_1LE1LF_1LD---_1LB0LG_1LF0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA0LC_0LD1LC_1RE1RF_1RD---_1RB0RG_1RF0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11052_05 : ~halts (TM_from_str "1RB1RC_1LA0RC_0RF1RD_1LE1LF_1RF0LD_0LG0RA_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11052_06 : ~halts (TM_from_str "1RB1RC_1LA0RC_0RF1RD_1LE1LF_1RF0LD_1LG0RA_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 6%nat E F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_11052_07 : ~halts (TM_from_str "1RB1RC_1LA0RC_1RD1LD_0LE0RC_0LF0RA_1LC0LG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA0LC_1LD1RD_0RE0LC_0RF0LA_1RC0RG_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C F E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11052_08 : ~halts (TM_from_str "1RB1RC_1LA0RC_1RE0RD_0LC0RG_1LF1LD_1RG0LE_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_11052_09 : ~halts (TM_from_str "1RB1RC_1LA0RC_1RE1LD_1LA0LD_1RG0RF_0RB---_1RA1RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11052_10 : ~halts (TM_from_str "1RB1RC_1LA0RC_1RF0LD_1LE1RD_1LA0LE_1RB0RG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_11052_11 : ~halts (TM_from_str "1RB1RC_1LA0RD_---0LD_1RA1RE_0LF0RB_0LG1LF_1RG1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11052_12 : ~halts (TM_from_str "1RB1RC_1LA0RD_---1LD_0RF0LE_1RF0LE_0LG0RA_1RA1LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11052_13 : ~halts (TM_from_str "1RB1RC_1LA0RD_---1LD_1RF0LE_1LA0LB_0LG0RG_0RB1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11052_14 : ~halts (TM_from_str "1RB1RC_1LA0RD_---1LD_1RF0LE_1LA0LE_0LG0RG_0RB1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.
