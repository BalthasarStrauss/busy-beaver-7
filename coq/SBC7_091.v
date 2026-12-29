(* SBC7_091.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 91) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_091_00 : ~halts (TM_from_str "1RB---_1LC0RE_1LD0LC_1RB0RF_1RD1RA_0RG0LD_0RE0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_091_01 : ~halts (TM_from_str "1RB---_1LC0RE_1LD0LC_1RB0RF_1RD1RA_0RG0LD_1LF0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_091_02 : ~halts (TM_from_str "1RB---_1LC0RE_1LD0LC_1RB0RF_1RD1RA_0RG0LF_0LA0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_091_03 : ~halts (TM_from_str "1RB---_1LC0RE_1LD0LC_1RB0RF_1RD1RF_0RG0LA_0LD0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001111 d1=001001 d1a=- *)
Lemma sbc7_091_04 : ~halts (TM_from_str "1RB---_1LC0RE_1LD1LB_1RB0LF_0RA1RF_0LB0LG_1LC0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LE_1RD1RB_1LB0RF_0LA1LF_0RB0RG_1RC0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;1;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_091_05 : ~halts (TM_from_str "1RB---_1LC0RE_1LD1LB_1RB0LF_1RG1RD_0LG1RF_1LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LE_1RD1RB_1LB0RF_1LG1LD_0RG1LF_1RC0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B D C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=111 *)
Lemma sbc7_091_06 : ~halts (TM_from_str "1RB---_1LC0RE_1LD1LC_1RB0LE_1LG1RF_0LF0RA_0RC0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LE_1RD1RC_1LB0RE_1RG1LF_0RF0LA_0LC0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] [1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_091_07 : ~halts (TM_from_str "1RB---_1LC0RE_1LE0LD_0LC0RA_0RF1LG_1RB1LA_0LD1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LE_1RE0RD_0RC0LA_0LF1RG_1LB1RA_0RD1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_091_08 : ~halts (TM_from_str "1RB---_1LC0RE_1LG0LD_1RE1LC_1RF0LB_0LF1RA_0RC1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_091_09 : ~halts (TM_from_str "1RB---_1LC0RE_1LG0LD_1RE1LC_1RF0LB_0LF1RA_1RE1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_091_10 : ~halts (TM_from_str "1RB---_1LC0RE_1RB0LD_1LB0LG_0RF1RA_1RB0LG_0LE0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LE_1LB0RD_1RB0RG_0LF1LA_1LB0RG_0RE0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E B G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_091_11 : ~halts (TM_from_str "1RB---_1LC0RE_1RB0LD_1LC0LD_1RF1RA_0LE0RG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_091_12 : ~halts (TM_from_str "1RB---_1LC0RE_1RB0LD_1RA0LF_1RC1RD_1LG0RE_0LC0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LE_1LB0RD_1LA0RF_1LC1LD_1RG0LE_0RC0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C G (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_091_13 : ~halts (TM_from_str "1RB---_1LC0RE_1RB0LD_1RC0LF_1RA1RD_1LG0RD_0LC0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LE_1LB0RD_1LC0RF_1LA1LD_1RG0LD_0RC0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C G (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1111 d1a=11 *)
Lemma sbc7_091_14 : ~halts (TM_from_str "1RB---_1LC0RE_1RC0LD_1RE1LF_0RF1RA_0LG0LD_1RA1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] [1;1] [0;0] 15000%N. Qed.
