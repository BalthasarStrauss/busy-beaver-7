(* SBC7_19380.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19380) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_19380_00 : ~halts (TM_from_str "1RB1LB_1LC1RE_1RB1LD_1LC0LA_---0RF_1LG0RG_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC1LE_1LB1RD_1RC0RA_---0LF_1RG0LG_0RC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F C D [0] [1] [1;1;0] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [1;1;0;1;1;0] [1;1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_19380_01 : ~halts (TM_from_str "1RB1LB_1LC1RF_1LD0LC_1RE0LB_1RG0RB_0LF0RD_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC1LF_1RD0RC_1LE0RB_1LG0LB_0RF0LD_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E B C [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=011100 d1=111100 d1a=1 *)
Lemma sbc7_19380_02 : ~halts (TM_from_str "1RB1LB_1LC1RG_---1LD_1RE0LF_1RA0RE_0LA0LA_0RE0LG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D E B [1] [0] [1;0;1] [0] [0;1;1;1;0;0] [1;1;1;1;0;0] [1;0;1;1;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=011110 d1a=01 *)
Lemma sbc7_19380_03 : ~halts (TM_from_str "1RB1LB_1LC1RG_---1LD_1RE0LF_1RA0RE_0LA0RA_0RE0LG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A E G [0] [0] [0;1;1] [0] [0;0;1;1;1;0] [0;1;1;1;1;0] [0;1;1;0;1;1] [0;1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_19380_04 : ~halts (TM_from_str "1RB1LB_1LC1RG_1RD1LD_1RE0RF_1RA0LA_1LE0RE_---0RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C F D [1] [0] [1;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=1 d0=0001 d1=1101 d1a=11 *)
Lemma sbc7_19380_05 : ~halts (TM_from_str "1RB1LB_1LC1RG_1RE0RD_0RB0LE_1RF1RB_0LA---_0RC1LG") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat B G D [1] [1] [0;1] [1] [0;0;0;1] [1;1;0;1] [0;1;0;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_19380_06 : ~halts (TM_from_str "1RB1LB_1RC0LA_1RD1LC_0LA1RE_---0RF_1RB1RG_1RF0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C F G [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_19380_07 : ~halts (TM_from_str "1RB1LB_1RC0LA_1RD1LC_0LA1RE_---0RF_1RB1RG_1RF1LD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C F G [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_19380_08 : ~halts (TM_from_str "1RB1LB_1RC0LA_1RD1LC_0LA1RE_---1LF_1RB1RG_1RF0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C F G [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19380_09 : ~halts (TM_from_str "1RB1LB_1RC0LB_0LA0RD_1RE0LG_1RG0RF_0RG---_1LB0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B E G [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19380_10 : ~halts (TM_from_str "1RB1LB_1RC0LB_0LA0RD_1RE1LG_1LB0RF_1RD0LB_---0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19380_11 : ~halts (TM_from_str "1RB1LB_1RC0LB_0LA0RD_1RE1LG_1LB0RF_1RD0LE_---0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19380_12 : ~halts (TM_from_str "1RB1LB_1RC0LB_0LA0RD_1RE1LG_1LB0RF_1RD1RA_---0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B E D [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19380_13 : ~halts (TM_from_str "1RB1LB_1RC0LB_0LA0RD_1RE1LG_1LF0RF_1RD0LB_---0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19380_14 : ~halts (TM_from_str "1RB1LB_1RC0LB_0LA0RD_1RE1LG_1LF0RF_1RD1RA_---0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B E D [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.
