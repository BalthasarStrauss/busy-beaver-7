(* SBC7_9889.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 9889) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_9889_00 : ~halts (TM_from_str "1RB1LF_0RC0RD_0RD0RB_1RE1RA_0LA0RF_0LE0LG_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_9889_01 : ~halts (TM_from_str "1RB1LF_0RC0RD_0RD0RB_1RE1RA_1RF0LA_0LE0LG_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_9889_02 : ~halts (TM_from_str "1RB1LF_0RC0RD_1LA0LE_1RE0RF_0RF0RD_0LC0LG_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0LD_1RA0RE_1LE0LF_0LF0LD_0RC0RG_1RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_9889_03 : ~halts (TM_from_str "1RB1LF_0RC0RD_1LA0RB_1RE1RA_0LA0LA_0LE0LG_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_9889_04 : ~halts (TM_from_str "1RB1LF_0RC0RD_1LA0RB_1RE1RA_0LA0LA_0LE0LG_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_9889_05 : ~halts (TM_from_str "1RB1LF_0RC0RD_1LA0RB_1RE1RA_0LA0RF_0LE0LG_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_9889_06 : ~halts (TM_from_str "1RB1LF_0RC0RD_1LA0RB_1RE1RA_0LA0RF_0LE0LG_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_9889_07 : ~halts (TM_from_str "1RB1LF_0RC0RD_1LA0RB_1RE1RA_0LA0RF_0LE1LG_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_9889_08 : ~halts (TM_from_str "1RB1LF_0RC0RD_1LA0RB_1RE1RA_1RF0LA_0LE1RG_---0LA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_9889_09 : ~halts (TM_from_str "1RB1LF_0RC0RD_1LA1LC_1RE1RB_1LC---_0LG0LB_0LE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0LD_1RA1RC_1LE1LB_1RC---_0RG0RB_0RE0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_9889_10 : ~halts (TM_from_str "1RB1LF_0RC0RD_1LC1RB_0RC1LE_0LA---_0LG0RC_1LA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0LD_1RC1LB_0LC1RE_0RA---_0RG0LC_1RA0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_9889_11 : ~halts (TM_from_str "1RB1LF_0RC0RD_1LC1RB_1RA1LE_0LA---_0LG0RC_1LA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0LD_1RC1LB_1LA1RE_0RA---_0RG0LC_1RA0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B G A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000101 d1=100101 d1a=1 *)
Lemma sbc7_9889_12 : ~halts (TM_from_str "1RB1LF_0RC0RD_1LD---_1RE0RB_0LA0RF_0LE1RG_1RE1RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;0;1] [1;0;0;1;0;1] [0;0;1;0;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_9889_13 : ~halts (TM_from_str "1RB1LF_0RC0RD_1LD0RD_1LE1RB_---1LF_1LG1LB_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0LD_1RD0LD_1RE1LB_---1RF_1RG1RB_0RA0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0101 d1a=01 *)
Lemma sbc7_9889_14 : ~halts (TM_from_str "1RB1LF_0RC0RD_1LD1RA_0LE1RG_0LC1LF_0LA0RB_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.
