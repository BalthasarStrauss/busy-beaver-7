(* SBC7_11220.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11220) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_11220_00 : ~halts (TM_from_str "1RB1RD_0LC0LG_0LD1RC_1RE1LB_0RF---_0RA0RE_0RA1LB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_11220_01 : ~halts (TM_from_str "1RB1RD_0LC0LG_0LD1RC_1RE1LB_0RF---_0RA0RE_0RA1RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_11220_02 : ~halts (TM_from_str "1RB1RD_0LC0LG_0LD1RC_1RE1LB_0RF---_0RA0RE_0RA1RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_11220_03 : ~halts (TM_from_str "1RB1RD_0LC0LG_0RD1LC_1RG0LE_1LF---_1RA1LC_0RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C G B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_11220_04 : ~halts (TM_from_str "1RB1RD_0LC0LG_1LD0RD_0LE1RF_1RF1LC_0RC0LB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0RC0RG_1RD0LD_0RE1LF_1LF1RC_0LC0RB_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat C C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001010 d1=010010 d1a=- *)
Lemma sbc7_11220_05 : ~halts (TM_from_str "1RB1RD_0LC0LG_1LD1LB_0RE0LF_0RA1RD_0LB---_1RD1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0RC0RG_1RD1RB_0LE0RF_0LA1LD_0RB---_1LD1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;0;1;0] [0;1;0;0;1;0] [0;1;0;0;1;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_11220_06 : ~halts (TM_from_str "1RB1RD_0LC0LG_1LD1RC_1RE0RA_1LF0LD_1LB1LF_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0RC0RG_1RD1LC_1LE0LA_1RF0RD_1RB1RF_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_11220_07 : ~halts (TM_from_str "1RB1RD_0LC0LG_1LE0RD_1RC1RF_1LF1LC_0LA0LB_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0RC0RG_1RE0LD_1LC1LF_1RF1RC_0RA0RB_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C F E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_11220_08 : ~halts (TM_from_str "1RB1RD_0LC0LG_1LE1RD_0RB0RE_1RF1LB_0RA0RF_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E F D (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000101 d1=001101 d1a=001 *)
Lemma sbc7_11220_09 : ~halts (TM_from_str "1RB1RD_0LC0LG_1LE1RD_0RB0RE_1RF1LB_0RA0RF_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B A F (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;0;1] [0;0;1;1;0;1] [1;1;0;1;1;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_11220_10 : ~halts (TM_from_str "1RB1RD_0LC0LG_1LE1RD_0RB0RE_1RF1LB_0RA0RF_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E F D (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_11220_11 : ~halts (TM_from_str "1RB1RD_0LC0LG_1LE1RD_0RB0RE_1RF1LB_0RA0RF_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E F D (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_11220_12 : ~halts (TM_from_str "1RB1RD_0LC0LG_1RF0RD_0LE---_1LB1RC_0RE0RG_0RA0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;0;1] [1;0;1;0] [1;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_11220_13 : ~halts (TM_from_str "1RB1RD_0LC0LG_1RF0RD_0LE---_1LB1RC_0RE0RG_0RA1LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;0;1] [1;0;1;0] [1;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011111 d1=111111 d1a=1111 *)
Lemma sbc7_11220_14 : ~halts (TM_from_str "1RB1RD_0LC0RA_0LE0LD_1RE0LE_1RF0RG_1RA0RE_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1;1;1;1] [1;1;1] 15000%N. Qed.
