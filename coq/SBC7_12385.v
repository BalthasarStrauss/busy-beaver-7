(* SBC7_12385.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12385) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=0011 d1a=- *)
Lemma sbc7_12385_00 : ~halts (TM_from_str "1RB1RG_1LC0RF_1LF0LD_0RE0LB_1RF---_1RA0LD_1LC0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B F E (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;0;1;1] [0;0;1;1] [0;0;1;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=0011 d1a=- *)
Lemma sbc7_12385_01 : ~halts (TM_from_str "1RB1RG_1LC0RF_1LF0LD_0RE0LB_1RF---_1RA0LD_1LF0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B F E (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;0;1;1] [0;0;1;1] [0;0;1;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_12385_02 : ~halts (TM_from_str "1RB1RG_1LC0RF_1LF1RD_---0LE_0RA0LC_1RG0LB_1LE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LF_1RF1LD_---0RE_0LA0RC_1LG0RB_1RE0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G F C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_12385_03 : ~halts (TM_from_str "1RB1RG_1LC0RF_1LF1RD_1RF1LE_0LA0LD_1RC1RA_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_12385_04 : ~halts (TM_from_str "1RB1RG_1LC0RF_1LF1RD_1RF1LE_0LA0LD_1RC1RA_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000001 d1=001001 d1a=001 *)
Lemma sbc7_12385_05 : ~halts (TM_from_str "1RB1RG_1LC0RF_1RA0LD_0LE0LG_0RF---_1LB0RG_0RA0LF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;0;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] [0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101100 d1=101101 d1a=- *)
Lemma sbc7_12385_06 : ~halts (TM_from_str "1RB1RG_1LC0RF_1RA0LD_0LE1LD_1RF1LC_0RC0LB_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C B A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;1;1;0;0] [1;0;1;1;0;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000001 d1=001001 d1a=001 *)
Lemma sbc7_12385_07 : ~halts (TM_from_str "1RB1RG_1LC0RF_1RA0LD_0LE1RB_0RF---_1LB0RG_0RA0LF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;0;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] [0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_12385_08 : ~halts (TM_from_str "1RB1RG_1LC0RF_1RA0LD_1LE0LG_1LA---_0LE1RC_1LF1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LF_1LA0RD_1RE0RG_1RA---_0RE1LC_1RF1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C G D (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [1;0;1;1;0;1] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100000 d1=100100 d1a=1001 *)
Lemma sbc7_12385_09 : ~halts (TM_from_str "1RB1RG_1LC0RF_1RA1LD_1LE0LF_0RF---_1LB0RG_0RA0LF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C B A (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;0;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1;0;0;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_12385_10 : ~halts (TM_from_str "1RB1RG_1LC0RF_1RA1LD_1RE1RG_---1LB_0RG0LB_1RA0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C B A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_12385_11 : ~halts (TM_from_str "1RB1RG_1LC0RF_1RB0LD_0RE1LD_0LB0LB_1RA1RC_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_12385_12 : ~halts (TM_from_str "1RB1RG_1LC0RF_1RB0LD_0RE1LD_0LB0LD_1RA0LB_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_12385_13 : ~halts (TM_from_str "1RB1RG_1LC0RF_1RB0LD_0RE1LD_0LB0LD_1RA1LD_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_12385_14 : ~halts (TM_from_str "1RB1RG_1LC0RF_1RB0LD_0RE1LD_0LB0LD_1RA1RC_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;0;1] [0;1;0;1] [1;1;0;1] [0;0] 15000%N. Qed.
