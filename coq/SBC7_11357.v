(* SBC7_11357.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11357) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=100000 d1=100100 d1a=1001 *)
Lemma sbc7_11357_00 : ~halts (TM_from_str "1RB1RD_1LC0RF_1RA1LD_1RE0LF_---1LF_1LB0RG_0RA0LF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C B A (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;0;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1;0;0;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_11357_01 : ~halts (TM_from_str "1RB1RD_1LC0RF_1RC0LD_0LE0RG_1LF1LA_0RA0LB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0LF_1LC0RD_0RE0LG_1RF1RA_0LA0RB_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A D B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_11357_02 : ~halts (TM_from_str "1RB1RD_1LC0RF_1RC0LD_0LE1RB_1LF1LA_0RA0LG_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0LF_1LC0RD_0RE1LB_1RF1RA_0LA0RG_1RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A D G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_11357_03 : ~halts (TM_from_str "1RB1RD_1LC0RF_1RC0LD_0LE1RB_1LF1LG_0RA0LB_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0LF_1LC0RD_0RE1LB_1RF1RG_0LA0RB_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A D B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_11357_04 : ~halts (TM_from_str "1RB1RD_1LC0RF_1RC0LD_0LE1RG_1LF1LA_0RA0LB_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0LF_1LC0RD_0RE1LG_1RF1RA_0LA0RB_1RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A D B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_11357_05 : ~halts (TM_from_str "1RB1RD_1LC0RF_1RC0LD_0LE1RG_1LF1LA_0RA0LG_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0LF_1LC0RD_0RE1LG_1RF1RA_0LA0RG_1RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A D G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=1101 *)
Lemma sbc7_11357_06 : ~halts (TM_from_str "1RB1RD_1LC0RF_1RC1LD_1LE0RG_1RB1RE_1RE1RA_---0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1;0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11357_07 : ~halts (TM_from_str "1RB1RD_1LC0RF_1RD0LB_0LF0RE_1RA0RF_0LA0RG_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11357_08 : ~halts (TM_from_str "1RB1RD_1LC0RF_1RD0LB_0LF0RE_1RA1RB_0LA0RG_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11357_09 : ~halts (TM_from_str "1RB1RD_1LC0RF_1RD0LB_1LB0RE_1RA0RG_0LA0RD_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11357_10 : ~halts (TM_from_str "1RB1RD_1LC0RF_1RD0LB_1LB0RE_1RA1RG_0LA0RD_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11357_11 : ~halts (TM_from_str "1RB1RD_1LC0RF_1RD0LB_1LB0RE_1RA1RG_0LA0RD_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11357_12 : ~halts (TM_from_str "1RB1RD_1LC0RF_1RD0LB_1LB0RE_1RA1RG_1LG0RD_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11357_13 : ~halts (TM_from_str "1RB1RD_1LC0RF_1RD0LB_1LF0RE_1RA1RB_0LA0RG_---0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001100 d1a=- *)
Lemma sbc7_11357_14 : ~halts (TM_from_str "1RB1RD_1LC0RF_1RE0LD_0LB0LG_1RA0RE_0RC---_0LA1LF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D C A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;1;0;0] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.
