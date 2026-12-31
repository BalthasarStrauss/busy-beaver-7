(* SBC7_14675.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14675) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=1101 d1a=11 *)
Lemma sbc7_14675_00 : ~halts (TM_from_str "1RB0RC_1LC1RD_0LG0LD_0RE1LE_0LF0RA_1RA0RG_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D A [1] [1] [0;1] [1] [1;0;0;1] [1;1;0;1] [0;1;0;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14675_01 : ~halts (TM_from_str "1RB0RC_1LC1RD_0RE0LD_1RE0RF_0RB0LA_0LG---_1RF0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14675_02 : ~halts (TM_from_str "1RB0RC_1LC1RD_0RE0LD_1RE1RF_0RB0LA_0LG---_0LE0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14675_03 : ~halts (TM_from_str "1RB0RC_1LC1RD_0RE0LD_1RE1RF_0RB0LA_0LG---_1RB0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14675_04 : ~halts (TM_from_str "1RB0RC_1LC1RD_0RF0LD_1RE0LE_0RB1RG_0RB0LA_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_14675_05 : ~halts (TM_from_str "1RB0RC_1LC1RD_1LA0LB_0RE0RA_0RF0LB_1RC0RG_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C A E [1] [0] [0;1;0] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [0;1;0;0;1;0] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=10011 d1=11111 d1a=111 *)
Lemma sbc7_14675_06 : ~halts (TM_from_str "1RB0RC_1LC1RD_1LE1RB_1RE1RG_0LF0LC_0LA0RC_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F D A [0] [1] [1;1;0] [1] [1;0;0;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=10011 d1=11111 d1a=111 *)
Lemma sbc7_14675_07 : ~halts (TM_from_str "1RB0RC_1LC1RD_1LE1RB_1RE1RG_0LF1LC_0LA0RC_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F D A [0] [1] [1;1;0] [1] [1;0;0;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=10011 d1=11111 d1a=111 *)
Lemma sbc7_14675_08 : ~halts (TM_from_str "1RB0RC_1LC1RD_1LE1RB_1RE1RG_0LF1RD_0LA0RC_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F D A [0] [1] [1;1;1] [1] [1;0;0;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1001 d1a=- *)
Lemma sbc7_14675_09 : ~halts (TM_from_str "1RB0RC_1LC1RD_1RD0LD_0RE1LE_0LF0LG_1RA---_0LA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E E D [1] [0] [0;1] [0] [1;0;1;1] [1;0;0;1] [0;1;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_14675_10 : ~halts (TM_from_str "1RB0RC_1LC1RD_1RF0LD_1LE0LG_1LC0LB_---0RA_0RD0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1LD_1LF0RD_1RE0RG_1RC0RB_---0LA_0LD0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14675_11 : ~halts (TM_from_str "1RB0RC_1LC1RD_1RF0LD_1RA0LE_1LD1LC_0RD0RG_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_14675_12 : ~halts (TM_from_str "1RB0RC_1LC1RE_---1LD_1LA0RG_0RG0RF_1LG1RE_1RF0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A E F [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_14675_13 : ~halts (TM_from_str "1RB0RC_1LC1RE_0LD1RA_0LE0LE_1RF1LC_0RG---_0RB0RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E G F [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_14675_14 : ~halts (TM_from_str "1RB0RC_1LC1RE_0LD1RA_0LE1LC_1RF1RC_0RG---_0RB0RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E G F [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.
