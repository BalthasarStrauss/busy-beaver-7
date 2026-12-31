(* SBC7_11328.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11328) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_11328_00 : ~halts (TM_from_str "1RB1RD_1LC0LD_0LE1RB_1RF1LC_0LD1LA_0RG---_0RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D F D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_11328_01 : ~halts (TM_from_str "1RB1RD_1LC0LD_0LE1RB_1RF1LC_0LD1LC_0RG---_0RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D F D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_11328_02 : ~halts (TM_from_str "1RB1RD_1LC0LD_0LE1RB_1RF1LC_0LD1RB_0RG---_0RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D F D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_11328_03 : ~halts (TM_from_str "1RB1RD_1LC0LD_0LE1RB_1RF1LC_0LD1RE_0RG---_0RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D F D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_11328_04 : ~halts (TM_from_str "1RB1RD_1LC0LD_0LE1RB_1RF1LC_1RC0LD_0RG---_0RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D F D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_11328_05 : ~halts (TM_from_str "1RB1RD_1LC0LD_0LE1RB_1RF1RC_0LD1LC_0RG---_0RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E G F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_11328_06 : ~halts (TM_from_str "1RB1RD_1LC0LD_0RB1RB_1RF1LE_0LB1RB_0RG---_0RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B G F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_11328_07 : ~halts (TM_from_str "1RB1RD_1LC0LD_0RB1RD_1RF1LE_0LB1RB_0RG---_0RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B G F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_11328_08 : ~halts (TM_from_str "1RB1RD_1LC0LD_0RE1RB_1RF1LE_0LB1RE_0RG---_0RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A G (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [1;0;0;1;0;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_11328_09 : ~halts (TM_from_str "1RB1RD_1LC0LD_0RF1RD_1RC1LE_1LG0LF_0RA0RC_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D C D (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_11328_10 : ~halts (TM_from_str "1RB1RD_1LC0LD_1LB0RA_0LE1RG_1RA0LF_1RC0LG_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E A G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_11328_11 : ~halts (TM_from_str "1RB1RD_1LC0LD_1RA0LB_1RE1RG_1RF0RC_0LF1LE_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010110 d1=010010 d1a=- *)
Lemma sbc7_11328_12 : ~halts (TM_from_str "1RB1RD_1LC0LD_1RC0RA_1LE0RB_0RA0LF_0LG---_1LD0RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G A B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11328_13 : ~halts (TM_from_str "1RB1RD_1LC0LD_1RD0LB_1LC0RE_1RF1RA_1LE0RG_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1101 d1a=- *)
Lemma sbc7_11328_14 : ~halts (TM_from_str "1RB1RD_1LC0LD_1RG0LD_1RE0RC_1LE0LF_1LC1LF_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0RD_1LG0RD_1LE0LC_1RE0RF_1RC1RF_---0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.
