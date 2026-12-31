(* SBC7_17246.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17246) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17246_00 : ~halts (TM_from_str "1RB1RG_0LC1LB_1RC1RD_1RE0RA_1RF0RG_0LB---_1RD0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_17246_01 : ~halts (TM_from_str "1RB1RG_0LC1LB_1RD1LB_1LE0RF_0LC1LC_---0RA_0RA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C F D [1] [0] [1] [0] [0;1;0;0] [1;1;0;0] [1;1;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=1100 d1a=- *)
Lemma sbc7_17246_02 : ~halts (TM_from_str "1RB1RG_0LC1LB_1RF0LD_1LE1LB_0LC0LE_0RA---_0LG0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC1RB_1LF0RD_1RE1RB_0RC0RE_0LA---_0RG0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [1;0] [0] [0;1;0;0] [1;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17246_03 : ~halts (TM_from_str "1RB1RG_0LC1LC_0RA1LD_0LE0RC_1RF0LC_0RA---_0RD1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_17246_04 : ~halts (TM_from_str "1RB1RG_0LC1LC_0RA1LD_0LE0RC_1RF0LC_0RB---_0RD1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D A [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17246_05 : ~halts (TM_from_str "1RB1RG_0LC1LC_0RA1LD_0LE0RF_1RF0LC_0RA---_0RD1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17246_06 : ~halts (TM_from_str "1RB1RG_0LC1LC_0RA1LD_0LE0RF_1RF0LC_0RB---_0RD0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17246_07 : ~halts (TM_from_str "1RB1RG_0LC1LC_0RA1LD_0LE0RF_1RF0LC_0RB---_0RD0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17246_08 : ~halts (TM_from_str "1RB1RG_0LC1LC_0RA1LD_0LE0RF_1RF0LC_0RB---_0RD1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17246_09 : ~halts (TM_from_str "1RB1RG_0LC1LC_0RA1LD_0LE0RF_1RF0LC_0RB---_0RD1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17246_10 : ~halts (TM_from_str "1RB1RG_0LC1LC_0RA1LD_0LE0RF_1RF0LC_0RB---_0RD1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_17246_11 : ~halts (TM_from_str "1RB1RG_0LC1LC_0RE0RD_1RC1RE_0RF0LE_1LG0RA_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat D F B [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17246_12 : ~halts (TM_from_str "1RB1RG_0LC1LD_0LA1RD_1LE1LG_1RE0RF_1LG0RD_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC1RD_0RA1LD_1RE1RG_1LE0LF_1RG0LD_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D D C [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=10011 d1=11111 d1a=111 *)
Lemma sbc7_17246_13 : ~halts (TM_from_str "1RB1RG_0LC1LD_0LE0RD_1LB1RF_1RF0RD_1LD1RA_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C A E [0] [1] [1;1;0] [1] [1;0;0;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=10011 d1=11111 d1a=111 *)
Lemma sbc7_17246_14 : ~halts (TM_from_str "1RB1RG_0LC1LD_0LE0RD_1LB1RF_1RF0RD_1RA0LD_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C A E [0] [1] [1;1;0] [1] [1;0;0;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1;1] [0;1;1] 15000%N. Qed.
