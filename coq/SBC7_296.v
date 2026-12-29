(* SBC7_296.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 296) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=010001 d1=010010 d1a=- *)
Lemma sbc7_296_00 : ~halts (TM_from_str "1RB---_0RC0LC_1RD0RA_1LE0LG_1LF0LE_0LG1RE_1RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RC_1LD0LA_1RE0RG_1RF0RE_0RG1LE_1LB0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B G F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;0;0;1] [0;1;0;0;1;0] [1;0;0;1;0;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011010 d1=111010 d1a=1 *)
Lemma sbc7_296_01 : ~halts (TM_from_str "1RB---_0RC0LC_1RD0RF_0LE0LE_1LG1LC_1RA1RE_1RC0LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G C B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;0;1;0] [1;1;1;0;1;0] [1;0;0;1;0;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_296_02 : ~halts (TM_from_str "1RB---_0RC0LC_1RD0RG_0LE0LE_1RG1LF_0LD1RG_1RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E G A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_296_03 : ~halts (TM_from_str "1RB---_0RC0LC_1RD0RG_0LE0LE_1RG1LF_0LD1RG_1RA1RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E G A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=101101 d1=111111 d1a=11111 *)
Lemma sbc7_296_04 : ~halts (TM_from_str "1RB---_0RC0LC_1RD1LE_1LC1RG_0LF1LB_0LA0RC_0RC1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RC_1LD1RE_1RC1LG_0RF1RB_0RA0LC_0LC1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat D E B (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;0;1;1;0;1] [1;1;1;1;1;1] [1;1;1;1;1;1] [1;1;1;1;1] [1;1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_296_05 : ~halts (TM_from_str "1RB---_0RC0LC_1RD1LF_0RE0LE_1LF1RG_0LC0RD_0RF1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_296_06 : ~halts (TM_from_str "1RB---_0RC0LC_1RD1LF_0RE1LA_1LB1RG_0LC0RD_0RF1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=011101 d1=011001 d1a=- *)
Lemma sbc7_296_07 : ~halts (TM_from_str "1RB---_0RC0LC_1RD1RF_1LE1LA_1LB0LD_0RB0RG_0RG0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RC_1LD1LF_1RE1RA_1RB0RD_0LB0LG_0LG0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B D E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;1;0;1] [0;1;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_296_08 : ~halts (TM_from_str "1RB---_0RC0LD_0LD0LB_1LE0RF_1LA0LF_1RG1LB_1RD0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_296_09 : ~halts (TM_from_str "1RB---_0RC0LD_0LD0RE_1RE0LE_0RF0RG_1LC1RB_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_296_10 : ~halts (TM_from_str "1RB---_0RC0LD_0LD0RE_1RE0LG_1RF0RA_1LB0LE_1RF1LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_296_11 : ~halts (TM_from_str "1RB---_0RC0LD_0LD0RE_1RE0LG_1RF0RA_1LB0LE_1RF1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_296_12 : ~halts (TM_from_str "1RB---_0RC0LD_0LD1RG_0LE1LC_0RF1RC_1LB0RB_1RF0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_296_13 : ~halts (TM_from_str "1RB---_0RC0LD_0RD0LA_1LC1RE_1LF0RC_1LB0LG_0LF0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RD_0LD0RA_1RC1LE_1RF0LC_1RB0RG_0RF0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E F B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_296_14 : ~halts (TM_from_str "1RB---_0RC0LD_0RD0LG_1LE1RB_1LF0LA_1RC0LE_1RE1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RD_0LD0RG_1RE1LB_1RF0RA_1LC0RE_1LE1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D E G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1] [0;1;0] 15000%N. Qed.
