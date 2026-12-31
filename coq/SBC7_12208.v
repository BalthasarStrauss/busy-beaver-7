(* SBC7_12208.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12208) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=001110 d1=111110 d1a=11 *)
Lemma sbc7_12208_00 : ~halts (TM_from_str "1RB1RG_0LC0LD_0LF1LD_0RE0LB_1RA0RD_1RG---_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C D G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;0] [1;1;1;1;1;0] [0;0;1;0;0;1] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12208_01 : ~halts (TM_from_str "1RB1RG_0LC0LD_0RA1LA_1RC1LE_1RF0RC_1RD1LB_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12208_02 : ~halts (TM_from_str "1RB1RG_0LC0LD_1LD0RC_0LE0RE_1RA1LF_0LA1LA_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC0RD_1RD0LC_0RE0LE_1LA1RF_0RA1RA_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_12208_03 : ~halts (TM_from_str "1RB1RG_0LC0LD_1LE1LD_1LE0RE_1RF1LB_---0LA_0RA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC0RD_1RE1RD_1RE0LE_1LF1RB_---0RA_0LA0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_12208_04 : ~halts (TM_from_str "1RB1RG_0LC0LD_1LE1LD_1LE0RE_1RF1LB_---0RA_1LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC0RD_1RE1RD_1RE0LE_1LF1RB_---0LA_1RC0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_12208_05 : ~halts (TM_from_str "1RB1RG_0LC0LD_1LE1LD_1LE0RE_1RF1LB_---1LA_1LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC0RD_1RE1RD_1RE0LE_1LF1RB_---1RA_1RC0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_12208_06 : ~halts (TM_from_str "1RB1RG_0LC0LD_1LE1RD_0RB---_1RF1LB_0RA0RF_0LC0RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E F G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000101 d1=001101 d1a=001 *)
Lemma sbc7_12208_07 : ~halts (TM_from_str "1RB1RG_0LC0LD_1LE1RD_0RB---_1RF1LB_0RA0RF_0RB0RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B A F (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;0;1] [0;0;1;1;0;1] [1;1;0;1;1;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_12208_08 : ~halts (TM_from_str "1RB1RG_0LC0LD_1LE1RD_0RB---_1RF1LB_0RA0RF_0RE0LA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E F G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_12208_09 : ~halts (TM_from_str "1RB1RG_0LC0LD_1LE1RD_0RB---_1RF1LB_0RA0RF_0RE0RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E F G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_12208_10 : ~halts (TM_from_str "1RB1RG_0LC0LD_1LE1RD_0RB---_1RF1LB_0RA0RF_1LA0RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E F G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000101 d1=001101 d1a=001 *)
Lemma sbc7_12208_11 : ~halts (TM_from_str "1RB1RG_0LC0LD_1LE1RD_0RB---_1RF1LB_0RA0RF_1LE0RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B A F (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;0;1] [0;0;1;1;0;1] [1;1;0;1;1;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_12208_12 : ~halts (TM_from_str "1RB1RG_0LC0LD_1LE1RD_0RB0LB_1RF1LB_1RA0RF_---0RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B A F (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_12208_13 : ~halts (TM_from_str "1RB1RG_0LC0LD_1LE1RD_0RB0LD_1RF1LB_1RA0RF_---0RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E F G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001110 d1=111110 d1a=11 *)
Lemma sbc7_12208_14 : ~halts (TM_from_str "1RB1RG_0LC0LD_1LF1LD_0RE0LB_1RA0RD_1RG---_1LA1RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C D G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;0] [1;1;1;1;1;0] [0;0;1;0;0;1] [1;1] [1;1;0] 15000%N. Qed.
