(* SBC7_2720.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2720) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2720_00 : ~halts (TM_from_str "1RB0LD_1LC0LG_1RE0LD_1LB0RE_1RF0RE_1LC0RE_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0RG_1LE0RD_1RB0LE_1LF0LE_1RC0LE_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2720_01 : ~halts (TM_from_str "1RB0LD_1LC0LG_1RE0LD_1LB0RF_1LA0RF_1RE0RC_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0RG_1LE0RD_1RB0LF_1RA0LF_1LE0LC_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2720_02 : ~halts (TM_from_str "1RB0LD_1LC0LG_1RE0LD_1LB0RF_1LA0RF_1RE0RF_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0RG_1LE0RD_1RB0LF_1RA0LF_1LE0LF_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2720_03 : ~halts (TM_from_str "1RB0LD_1LC0LG_1RE0LD_1LB0RF_1LA0RF_1RE0RF_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0RG_1LE0RD_1RB0LF_1RA0LF_1LE0LF_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2720_04 : ~halts (TM_from_str "1RB0LD_1LC0LG_1RE0LD_1LB0RF_1LC0RF_1RE0RC_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0RG_1LE0RD_1RB0LF_1RC0LF_1LE0LC_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2720_05 : ~halts (TM_from_str "1RB0LD_1LC0LG_1RE0LD_1LB0RF_1LC0RF_1RE0RF_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0RG_1LE0RD_1RB0LF_1RC0LF_1LE0LF_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=0101 d1a=- *)
Lemma sbc7_2720_06 : ~halts (TM_from_str "1RB0LD_1LC0LG_1RE1LD_1LB0RF_1LA0RD_1RD1RE_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0RG_1LE1RD_1RB0LF_1RA0LD_1LD1LE_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_2720_07 : ~halts (TM_from_str "1RB0LD_1LC0RA_0LE0RD_1LF1RE_1LA0RA_0LC0LG_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LA_0RE0LD_1RF1LE_1RA0LA_0RC0RG_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A E F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_2720_08 : ~halts (TM_from_str "1RB0LD_1LC0RA_0LE0RD_1LF1RE_1LA0RA_0LC0LG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LA_0RE0LD_1RF1LE_1RA0LA_0RC0RG_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A E F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_2720_09 : ~halts (TM_from_str "1RB0LD_1LC0RA_0LE1LD_1LE---_1RF0LG_0RG0RA_1LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LA_0RE1RD_1RE---_1LF0RG_0LG0LA_1RC0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2720_10 : ~halts (TM_from_str "1RB0LD_1LC0RA_0LG1RD_1LE1RD_0LB1LF_0RA0LE_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LA_0RG1LD_1RE1LD_0RB1RF_0LA0RE_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2720_11 : ~halts (TM_from_str "1RB0LD_1LC0RA_0LG1RD_1LE1RD_0LB1LF_0RA0LE_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LA_0RG1LD_1RE1LD_0RB1RF_0LA0RE_1LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_2720_12 : ~halts (TM_from_str "1RB0LD_1LC0RA_0RA0RD_0LG1RE_0RF0RE_0RB0LE_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_2720_13 : ~halts (TM_from_str "1RB0LD_1LC0RA_0RA0RD_0LG1RE_0RF0RE_0RB0LG_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_2720_14 : ~halts (TM_from_str "1RB0LD_1LC0RA_0RA0RD_0LG1RE_0RF0RE_0RB0RB_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.
