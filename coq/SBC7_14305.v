(* SBC7_14305.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14305) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_14305_00 : ~halts (TM_from_str "1RB0LF_1RC1RF_0LD---_1RE0LE_1LA0RF_1RD0LG_0RB0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F E D [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_14305_01 : ~halts (TM_from_str "1RB0LF_1RC1RF_0LD---_1RE0LE_1LA0RF_1RD0LG_0RB1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G F D [0] [0] [0;1] [0] [1;1;0;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001011 d1=001010 d1a=- *)
Lemma sbc7_14305_02 : ~halts (TM_from_str "1RB0LF_1RC1RF_0LD0RB_0RE1RD_0LF0RA_1LG---_0LA0LC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B C [0] [1] [0;1;0] [1] [0;0;1;0;1;1] [0;0;1;0;1;0] [0;1;0;0;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1101 d1=1111 d1a=1 *)
Lemma sbc7_14305_03 : ~halts (TM_from_str "1RB0LF_1RC1RF_0LD1RF_1LB1LE_1RE1RA_0RA0RG_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F B [1] [1] [0;1] [1] [1;1;0;1] [1;1;1;1] [0;1;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14305_04 : ~halts (TM_from_str "1RB0LF_1RC1RF_0RD1LG_1LE0LG_0LB0RC_1LE---_0RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_14305_05 : ~halts (TM_from_str "1RB0LF_1RC1RF_1LD0RE_1LA1LC_0RG0LC_---1RB_0LA1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_14305_06 : ~halts (TM_from_str "1RB0LF_1RC1RF_1LD1LG_0LG0LE_---1RF_0LC1LA_0LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1LF_1RD1RG_0RG0RE_---1LF_0RC1RA_0RA0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat C A C [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_14305_07 : ~halts (TM_from_str "1RB0LF_1RC1RF_1RD1RD_0LE---_1LF0RF_0RG0LF_1LD1RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E G B [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_14305_08 : ~halts (TM_from_str "1RB0LF_1RC1RG_0LD---_0LB1LE_1RF1LD_0LD1RA_0RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A F [1] [1] [1] [1] [0;1;1;1] [1;1;1;1] [1;1;1;1] [1] [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14305_09 : ~halts (TM_from_str "1RB0LF_1RC1RG_0LD1RD_1LA0RE_1RD---_1LG0RA_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1LG_0RD1LD_1RA0LE_1LD---_1RG0LA_0RA0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E G A [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_14305_10 : ~halts (TM_from_str "1RB0LF_1RC1RG_0RD0LC_0LE0RB_1LA---_1LD0RG_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B A [0] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_14305_11 : ~halts (TM_from_str "1RB0LF_1RC1RG_0RD0LC_0LE0RE_1LA1RG_1LD0RG_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B A [0] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=001111 d1=001101 d1a=- *)
Lemma sbc7_14305_12 : ~halts (TM_from_str "1RB0LF_1RC1RG_0RD0LE_1LE0RA_0LA1RA_0RA1LD_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D B G [1] [1] [0;1;0] [1] [0;0;1;1;1;1] [0;0;1;1;0;1] [0;1;0;0;1;1] (@nil Sym) [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=101011 d1=101101 d1a=- *)
Lemma sbc7_14305_13 : ~halts (TM_from_str "1RB0LF_1RC1RG_0RD0RB_1LE1RA_0LA1LC_1RD1LE_---1RC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F B C [0] [1] [0;1;0] [1] [1;0;1;0;1;1] [1;0;1;1;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14305_14 : ~halts (TM_from_str "1RB0LF_1RC1RG_0RD0RB_1RE0LD_0LA---_1LA1RF_1RC0LC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F C G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.
