(* SBC7_14306.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14306) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14306_00 : ~halts (TM_from_str "1RB0LF_1RC1RG_0RD0RB_1RE0LF_0LA---_1LA1RF_1RC0LC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F C G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14306_01 : ~halts (TM_from_str "1RB0LF_1RC1RG_0RD0RB_1RE0LF_0LD---_1LA1RF_1RC0LC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F C G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001111 d1=001101 d1a=- *)
Lemma sbc7_14306_02 : ~halts (TM_from_str "1RB0LF_1RC1RG_0RD0RE_1LE1RF_0LA1RB_1LC0LD_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D B C [0] [1] [0;1;0] [1] [0;0;1;1;1;1] [0;0;1;1;0;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14306_03 : ~halts (TM_from_str "1RB0LF_1RC1RG_0RD0RG_1RE0LC_0LA---_1LA1RF_1RC1RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F C D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_14306_04 : ~halts (TM_from_str "1RB0LF_1RC1RG_0RD1LA_1LE0RB_1RE0LC_1LD0RG_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B A [1] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_14306_05 : ~halts (TM_from_str "1RB0LF_1RC1RG_0RD1LF_0LE0RB_1LA---_1LD0LG_0RA0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B A [0] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=001111 d1=001101 d1a=- *)
Lemma sbc7_14306_06 : ~halts (TM_from_str "1RB0LF_1RC1RG_0RD1RB_1LE0RA_0LA1RA_0RA1LD_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D B G [1] [1] [0;1;0] [1] [0;0;1;1;1;1] [0;0;1;1;0;1] [0;1;0;0;1;1] (@nil Sym) [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=1011 d1a=1011 *)
Lemma sbc7_14306_07 : ~halts (TM_from_str "1RB0LF_1RC1RG_0RD1RD_0LE0RB_1RF0RC_1LA0LD_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D C [0] [0] [1;0] [0] [0;1;0;0] [1;0;1;1] [1;0;1;0] [1;0;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14306_08 : ~halts (TM_from_str "1RB0LF_1RC1RG_1LD0LE_0LA0LC_0RC0RA_0LG---_1LC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1LG_1RD0RE_0RA0RC_0LC0LA_0RG---_1RC0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B E F [1] [0] [0;1] [0] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_14306_09 : ~halts (TM_from_str "1RB0LF_1RC1RG_1LD0RA_0LC0LE_1RA0LF_0LB1RF_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [0] [1] [1;0] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1] [1;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_14306_10 : ~halts (TM_from_str "1RB0LF_1RC1RG_1LD0RA_0LC0LE_1RA0LF_0LB1RG_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [0] [1] [1;0] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1] [1;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_14306_11 : ~halts (TM_from_str "1RB0LF_1RC1RG_1LD1LA_0RA0RE_0RG0LC_1LE---_1RD1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G D [0] [0] [1;0] [0] [0;1;1;0] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=1 d0=0001 d1=1101 d1a=11 *)
Lemma sbc7_14306_12 : ~halts (TM_from_str "1RB0LF_1RC1RG_1LD1LE_0LE1LC_0LA0RF_0LC1RB_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC1LG_1RD1RE_0RE1RC_0RA0LF_0RC1LB_---1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat B E F [1] [1] [0;1] [1] [0;0;0;1] [1;1;0;1] [0;1;0;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=111110 d1=111111 d1a=- *)
Lemma sbc7_14306_13 : ~halts (TM_from_str "1RB0LF_1RC1RG_1RD0RA_1LE0LF_0LA1RE_1RA1LD_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A B [1] [0] [0;1] [0] [1;1;1;1;1;0] [1;1;1;1;1;1] [0;1;0;1;0;1] (@nil Sym) [1;1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1000 d1a=- *)
Lemma sbc7_14306_14 : ~halts (TM_from_str "1RB0LF_1RC1RG_1RD1LE_0LC0RB_0LG0LF_1LD0RG_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A G [1] [0] [0;1] [0] [1;0;1;0] [1;0;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.
