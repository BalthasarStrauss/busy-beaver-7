(* SBC7_10712.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10712) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10712_00 : ~halts (TM_from_str "1RB1RB_1RC0LF_0RD0RG_1LE0RA_0LB1LA_1LE0LD_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10712_01 : ~halts (TM_from_str "1RB1RB_1RC0LF_0RD0RG_1LE0RA_0LB1LA_1LE0LF_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10712_02 : ~halts (TM_from_str "1RB1RB_1RC0LF_0RD0RG_1LE0RA_0LB1LA_1LE1RE_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_10712_03 : ~halts (TM_from_str "1RB1RB_1RC0LF_0RD1LG_1LE0RA_0LB---_1LE0LD_0RC0RG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_10712_04 : ~halts (TM_from_str "1RB1RB_1RC0LF_0RD1LG_1LE0RA_0LB---_1LE0LF_0RC0RG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_10712_05 : ~halts (TM_from_str "1RB1RB_1RC0LF_0RD1LG_1LE0RA_0LB---_1LE1RE_0RC0RG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111001 d1=101001 d1a=- *)
Lemma sbc7_10712_06 : ~halts (TM_from_str "1RB1RB_1RC0LF_0RD1RB_0LE0RA_0RF0RG_1LG0LD_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;1;0;0;1] [1;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111001 d1=101001 d1a=- *)
Lemma sbc7_10712_07 : ~halts (TM_from_str "1RB1RB_1RC0LF_0RD1RB_0LE0RA_0RF1RC_1LG0LD_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;1;0;0;1] [1;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111001 d1=101001 d1a=- *)
Lemma sbc7_10712_08 : ~halts (TM_from_str "1RB1RB_1RC0LF_0RD1RB_0LE0RA_0RF1RE_1LG0LD_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;1;0;0;1] [1;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_10712_09 : ~halts (TM_from_str "1RB1RB_1RC0LF_1LD0RA_1LE0LD_0LA0LB_1RC0RG_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1LC0RF_1RD0LA_1RE0RD_0RA0RB_1LC0LG_1LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B D B (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_10712_10 : ~halts (TM_from_str "1RB1RB_1RC0LF_1LD0RA_1LE0LD_0LA0LB_1RC1LG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1LC0RF_1RD0LA_1RE0RD_0RA0RB_1LC1RG_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D E (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10712_11 : ~halts (TM_from_str "1RB1RB_1RC0LF_1LD0RB_0LA0LE_1LG1LC_0RA0LD_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1LC0RF_1RD0LB_0RA0RE_1RG1RC_0LA0RD_---1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_10712_12 : ~halts (TM_from_str "1RB1RB_1RC0LF_1LD1LG_0LE1LD_1RA0LC_---0RE_0LE0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1LC0RF_1RD1RG_0RE1RD_1LA0RC_---0LE_0RE0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_10712_13 : ~halts (TM_from_str "1RB1RB_1RC0LF_1LD1LG_0LE1LD_1RA0LC_---0RE_0LE1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1LC0RF_1RD1RG_0RE1RD_1LA0RC_---0LE_0RE1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_10712_14 : ~halts (TM_from_str "1RB1RB_1RC0LF_1LD1LG_0LE1LD_1RA0LC_---0RE_0RD0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1LC0RF_1RD1RG_0RE1RD_1LA0RC_---0LE_0LD0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.
