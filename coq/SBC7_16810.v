(* SBC7_16810.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16810) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16810_00 : ~halts (TM_from_str "1RB1RD_0LC0RF_1LD1LC_1RE0LC_1LD0RA_1RG0RE_---1LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16810_01 : ~halts (TM_from_str "1RB1RD_0LC0RF_1RC1RD_0RE0RG_1LB0LE_---1LE_1RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16810_02 : ~halts (TM_from_str "1RB1RD_0LC0RF_1RC1RD_0RE0RG_1LB0LE_---1LE_1RA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_16810_03 : ~halts (TM_from_str "1RB1RD_0LC0RF_1RD1LD_0RE0LF_0RG1RA_0LB---_1RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B G E [0] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16810_04 : ~halts (TM_from_str "1RB1RD_0LC0RF_1RE0LD_1LC1LG_1LD0RA_0RE1LC_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16810_05 : ~halts (TM_from_str "1RB1RD_0LC0RF_1RF0LD_0RE0LF_1LB1RC_0RA1LG_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D D C [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16810_06 : ~halts (TM_from_str "1RB1RD_0LC0RF_1RF0LD_0RE1RB_1LB1RC_0RA1LG_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D D C [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=000110 d1=100110 d1a=1 *)
Lemma sbc7_16810_07 : ~halts (TM_from_str "1RB1RD_0LC0RF_1RF1LD_0RE0LB_0RB1LC_0RG0LF_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C G E [0] [0] [0;1;0] [0] [0;0;0;1;1;0] [1;0;0;1;1;0] [0;1;0;0;1;0] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16810_08 : ~halts (TM_from_str "1RB1RD_0LC0RF_1RG1RD_0RE0RG_1LB0LE_---1LE_1RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16810_09 : ~halts (TM_from_str "1RB1RD_0LC0RF_1RG1RD_0RE0RG_1LB0LE_---1LE_1RA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_16810_10 : ~halts (TM_from_str "1RB1RD_0LC0RG_0RA1LC_1RE0LF_1LD0RA_1LD0LE_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat D G A [1] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_16810_11 : ~halts (TM_from_str "1RB1RD_0LC0RG_0RF0RD_0LE---_1RC0LG_1LD1RA_0RF0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_16810_12 : ~halts (TM_from_str "1RB1RD_0LC0RG_1LD1LC_0LE0LB_1LF0RA_1LG---_0RA1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0RC0LG_1RD1RC_0RE0RB_1RF0LA_1RG---_0LA1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B C [1] [0] [0;1] [0] [1;1;0;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16810_13 : ~halts (TM_from_str "1RB1RD_0LC0RG_1LD1LC_1RE0LC_1LF0RA_---1LA_0RE1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16810_14 : ~halts (TM_from_str "1RB1RD_0LC0RG_1LE1RD_1LE---_1RF0LC_1RA0RA_0RF1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
