(* SBC7_14727.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14727) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14727_00 : ~halts (TM_from_str "1RB0RD_0LC1LG_1RD0LD_0RE0LG_1LB1RF_0RB1RB_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14727_01 : ~halts (TM_from_str "1RB0RD_0LC1LG_1RD0LD_0RE1RB_1LB1RF_0RB0LC_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14727_02 : ~halts (TM_from_str "1RB0RD_0LC1LG_1RD0LD_0RE1RF_1LB1RC_0LB---_0RC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14727_03 : ~halts (TM_from_str "1RB0RD_0LC1LG_1RD1LB_0RE0LA_1RA1RF_0RA0RD_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat B F D [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=01110 d1=11110 d1a=1 *)
Lemma sbc7_14727_04 : ~halts (TM_from_str "1RB0RD_0LC1LG_1RD1LC_1RF0RE_1RD0RB_1RA1RA_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [1] [0] [0;0;1;1] [0] [0;1;1;1;0] [1;1;1;1;0] [0;0;1;1;1] [1] [0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_14727_05 : ~halts (TM_from_str "1RB0RD_0LC1RA_1RD1LC_1RE1LB_1LD0RF_0RA0RG_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F D [1] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_14727_06 : ~halts (TM_from_str "1RB0RD_0LC1RC_1LE1RD_0LE0RF_1RF0LE_1LC1RG_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A F [0] [0] [1;1] [0] [1;0;0;0] [1;0;1;0] [1;1;1;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14727_07 : ~halts (TM_from_str "1RB0RD_0LC1RD_1LE1LA_1RC0LE_0RA0LF_1LC1LG_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC1LD_1RE1RA_1LC0RE_0LA0RF_1RC1RG_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F D [1] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14727_08 : ~halts (TM_from_str "1RB0RD_0LC1RE_0LD1LC_1RA1RE_0RF0RA_0RG0LA_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14727_09 : ~halts (TM_from_str "1RB0RD_0LC1RE_0LD1LC_1RA1RE_0RF0RA_0RG0LA_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14727_10 : ~halts (TM_from_str "1RB0RD_0LC1RE_0LD1LC_1RA1RE_0RF0RA_1RG0LA_1LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14727_11 : ~halts (TM_from_str "1RB0RD_0LC1RE_0LD1LC_1RA1RE_0RF0RA_1RG0LA_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14727_12 : ~halts (TM_from_str "1RB0RD_0LC1RE_0LD1LC_1RA1RE_0RF0RA_1RG0LA_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14727_13 : ~halts (TM_from_str "1RB0RD_0LC1RE_0LD1LC_1RA1RE_0RF0RA_1RG0LA_1LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14727_14 : ~halts (TM_from_str "1RB0RD_0LC1RE_0LD1LC_1RA1RE_0RF0RA_1RG0LA_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.
