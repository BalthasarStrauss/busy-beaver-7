(* SBC7_18832.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18832) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18832_00 : ~halts (TM_from_str "1RB0RA_1LC0RF_1RA1LD_1LE1LG_0LB0LD_1RB1LF_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LF_1LA1RD_1RE1RG_0RB0RD_1LB1RF_---0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1110 d1a=11 *)
Lemma sbc7_18832_01 : ~halts (TM_from_str "1RB0RA_1LC0RF_1RD0LD_0LE1RF_1LC0LF_0RA0RG_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A F [0] [0] [0;1] [0] [0;0;1;0] [1;1;1;0] [0;1;0;1] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1110 d1a=11 *)
Lemma sbc7_18832_02 : ~halts (TM_from_str "1RB0RA_1LC0RF_1RD0LD_0LE1RF_1LC0LF_0RA0RG_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A F [0] [0] [0;1] [0] [0;0;1;0] [1;1;1;0] [0;1;0;1] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1110 d1a=11 *)
Lemma sbc7_18832_03 : ~halts (TM_from_str "1RB0RA_1LC0RF_1RD0LD_0LE1RF_1LC0LF_0RA0RG_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A F [0] [0] [0;1] [0] [0;0;1;0] [1;1;1;0] [0;1;0;1] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1110 d1a=11 *)
Lemma sbc7_18832_04 : ~halts (TM_from_str "1RB0RA_1LC0RF_1RD0LD_0LE1RF_1LC0LF_0RA0RG_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A F [0] [0] [0;1] [0] [0;0;1;0] [1;1;1;0] [0;1;0;1] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1110 d1a=11 *)
Lemma sbc7_18832_05 : ~halts (TM_from_str "1RB0RA_1LC0RF_1RD0LD_0LE1RF_1LC0LF_0RA1RG_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A F [0] [0] [0;1] [0] [0;0;1;0] [1;1;1;0] [0;1;0;1] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_18832_06 : ~halts (TM_from_str "1RB0RA_1LC0RF_1RE0LD_1LE0LB_0LB0RA_1RA1RG_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A B [0] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=0000 d1=0001 d1a=1 *)
Lemma sbc7_18832_07 : ~halts (TM_from_str "1RB0RA_1LC0RG_0LD0LB_1RD1LE_0LC1LF_---1LG_1RA1LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B A A [1] [0] [1] [0] [0;0;0;0] [0;0;0;1] [1;1;1;1] [1] [0;0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_18832_08 : ~halts (TM_from_str "1RB0RA_1LC0RG_0RA0LD_0LE---_1RD1LF_1RG0LC_1LB0RC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A C [0] [0] [0;1;1] [0] [0;0;0;0;1;0] [0;1;0;0;1;0] [0;1;1;0;1;1] [0;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_18832_09 : ~halts (TM_from_str "1RB0RA_1LC0RG_0RA0LD_1LE1RE_0LF---_1RC1RB_1LE0RC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F A G [0] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_18832_10 : ~halts (TM_from_str "1RB0RA_1LC0RG_0RA1LD_1RE---_1LF0LE_1RG0LC_1LB0RC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A C [0] [0] [0;1;1] [0] [0;0;0;0;1;0] [0;1;0;0;1;0] [0;1;1;0;1;1] [0;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18832_11 : ~halts (TM_from_str "1RB0RA_1LC0RG_0RE0LD_0LB0LE_1RG0LF_1RA---_0RA1LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A G [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1110 d1a=1 *)
Lemma sbc7_18832_12 : ~halts (TM_from_str "1RB0RA_1LC0RG_1LF0LD_0LE1LD_0RF1LC_1RA---_1LF0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A B [0] [0] [1;0] [0] [1;1;0;0] [1;1;1;0] [1;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1110 d1a=11 *)
Lemma sbc7_18832_13 : ~halts (TM_from_str "1RB0RA_1LC0RG_1RD0LD_0LE1RF_1LC0LG_0RA---_0RA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A G [0] [0] [0;1] [0] [0;0;1;0] [1;1;1;0] [0;1;0;1] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1011 d1a=1011 *)
Lemma sbc7_18832_14 : ~halts (TM_from_str "1RB0RA_1LC0RG_1RF0LD_0LE---_1LC0LG_0LA1RC_0RA1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G A [0] [0] [0;1] [0] [1;0;0;0] [1;0;1;1] [0;1;0;1] [1;0;1;1] [0;0;0] 15000%N. Qed.
