(* SBC7_090.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 90) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=1 d0=10 d1=11 d1a=11 *)
Lemma sbc7_090_00 : ~halts (TM_from_str "1RB---_1LC0RE_0LB0LD_1RE1LA_1LF1RG_0LF1LD_1LB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LE_0RB0RD_1LE1RA_1RF1LG_0RF1RD_1RB0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 1%nat G C B (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;0] [1;1] [0;0] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_090_01 : ~halts (TM_from_str "1RB---_1LC0RE_0LE0LD_1LB0LG_0RF1RA_1RB0LC_0LE0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LE_0RE0RD_1RB0RG_0LF1LA_1LB0RC_0RE0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E B G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_090_02 : ~halts (TM_from_str "1RB---_1LC0RE_0LE0LD_1RE1LC_1RF1LG_1RB1RA_1RC1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1111 d1a=11 *)
Lemma sbc7_090_03 : ~halts (TM_from_str "1RB---_1LC0RE_0LF0LD_1RE1LC_0RC0LG_1RA0RD_0RF0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] [1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1111 d1a=11 *)
Lemma sbc7_090_04 : ~halts (TM_from_str "1RB---_1LC0RE_0LF0LD_1RE1LC_0RC1RA_1RA1RG_1LF1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] [1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_090_05 : ~halts (TM_from_str "1RB---_1LC0RE_0LG0LD_1LE0RA_1RF0LB_0RB1RA_0RE0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_090_06 : ~halts (TM_from_str "1RB---_1LC0RE_0LG0LD_1RE0LA_0RF0LB_0RB1RF_0LB0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_090_07 : ~halts (TM_from_str "1RB---_1LC0RE_0LG0LD_1RE1LC_1RF0LB_0RB1RA_0RE0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_090_08 : ~halts (TM_from_str "1RB---_1LC0RE_0RD0LC_0LB1LA_1RF1RA_1RB0RG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 6%nat C F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1110 d1a=111 *)
Lemma sbc7_090_09 : ~halts (TM_from_str "1RB---_1LC0RE_0RF0LD_0LE0LB_1RD1RA_1RE0LG_1RG1LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F B D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;0] [1;0;1;0] [1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_090_10 : ~halts (TM_from_str "1RB---_1LC0RE_0RF1RD_0LD0LB_1RC1LF_1LG0LA_0LE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LE_0LF1LD_0RD0RB_1LC1RF_1RG0RA_0RE0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [0;1;1;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_090_11 : ~halts (TM_from_str "1RB---_1LC0RE_0RG0LD_1RE0LG_1RF0LG_1RB1RA_1LC1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_090_12 : ~halts (TM_from_str "1RB---_1LC0RE_1LA1LD_1RE0LG_1RB1RF_0LB1LD_1LF1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LE_1RA1RD_1LE0RG_1LB1LF_0RB1RD_1RF1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_090_13 : ~halts (TM_from_str "1RB---_1LC0RE_1LD0LC_1RB0LF_1RB0RA_1LG1LC_0RF1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LE_1RD0RC_1LB0RF_1LB0LA_1RG1RC_0LF1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_090_14 : ~halts (TM_from_str "1RB---_1LC0RE_1LD0LC_1RB0RF_1RD1RA_0RG0LA_1LF0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.
