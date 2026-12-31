(* SBC7_18790.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18790) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1011 d1a=1 *)
Lemma sbc7_18790_00 : ~halts (TM_from_str "1RB0LG_1LC1RD_---0LD_1RA1LE_1LG0RF_0RA0LB_0RC0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [0;0;1;1] [1;0;1;1] [1;0;1;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_18790_01 : ~halts (TM_from_str "1RB0LG_1LC1RD_---0LD_1RA1LE_1LG0RF_0RE0LB_0RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E E D [1] [0] [0;1] [0] [0;1;1;0] [0;1;1;1] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_18790_02 : ~halts (TM_from_str "1RB0LG_1LC1RD_0LB1LD_0RE0RC_0RB0LF_1LA---_1RE1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E E D [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_18790_03 : ~halts (TM_from_str "1RB0LG_1LC1RD_0LE0RD_0RF0LC_1LA1RE_1RG---_1RC0LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C G F [0] [1] [0;1;0] [1] [0;0;0;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] [0;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_18790_04 : ~halts (TM_from_str "1RB0LG_1LC1RD_0LE0RD_0RF0LE_1LA1RE_1RG---_1RC0LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C G F [0] [1] [0;1;0] [1] [0;0;0;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] [0;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_18790_05 : ~halts (TM_from_str "1RB0LG_1LC1RD_0LF0LD_1RA0LE_0RB1RC_0RA1LC_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A D [0] [0] [0;1] [0] [0;1;1;0] [0;1;1;1] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_18790_06 : ~halts (TM_from_str "1RB0LG_1LC1RD_1LD0RD_0LF0RE_0RC---_1RE1LA_0LB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1LD_1RD0LD_0RF0LE_0LC---_1LE1RA_0RB0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C G B [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=111 d1=101 d1a=101 *)
Lemma sbc7_18790_07 : ~halts (TM_from_str "1RB0LG_1LC1RD_1LE0RB_0RE0RG_1RC1LF_1RA1LC_---0LF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F G D [1] [0] [1] [0] [1;1;1] [1;0;1] [1;1;1] [1;0;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18790_08 : ~halts (TM_from_str "1RB0LG_1LC1RE_---0LD_1LA0RE_1RF1RC_0RA0RE_1LA1RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G F C [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18790_09 : ~halts (TM_from_str "1RB0LG_1LC1RE_---0LD_1LA0RE_1RF1RC_0RA0RE_1LA1RG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G F C [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011101 d1=001101 d1a=- *)
Lemma sbc7_18790_10 : ~halts (TM_from_str "1RB0LG_1LC1RE_---1LD_0LE0RD_1RF0LA_0RA1RC_0LD0LF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A D E [0] [0] [0;1;1] [0] [0;1;1;1;0;1] [0;0;1;1;0;1] [0;1;1;0;1;1] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011101 d1=001101 d1a=- *)
Lemma sbc7_18790_11 : ~halts (TM_from_str "1RB0LG_1LC1RE_---1LD_0LE0RD_1RF0LA_0RA1RC_0LD0LG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A D E [0] [0] [0;1;1] [0] [0;1;1;1;0;1] [0;0;1;1;0;1] [0;1;1;0;1;1] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011101 d1=001101 d1a=- *)
Lemma sbc7_18790_12 : ~halts (TM_from_str "1RB0LG_1LC1RE_---1LD_0LE0RD_1RF0LA_0RA1RC_0LD1LF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A D E [0] [0] [0;1;1] [0] [0;1;1;1;0;1] [0;0;1;1;0;1] [0;1;1;0;1;1] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011101 d1=001101 d1a=- *)
Lemma sbc7_18790_13 : ~halts (TM_from_str "1RB0LG_1LC1RE_---1LD_0LE0RD_1RF0LA_0RA1RC_0LD1LG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A D E [0] [0] [0;1;1] [0] [0;1;1;1;0;1] [0;0;1;1;0;1] [0;1;1;0;1;1] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=000111 d1=010111 d1a=01 *)
Lemma sbc7_18790_14 : ~halts (TM_from_str "1RB0LG_1LC1RE_---1LD_0LE1LB_1RF0LA_0RG0RF_1LD1RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D B F [1] [1] [1;0;1] [1] [0;0;0;1;1;1] [0;1;0;1;1;1] [1;0;1;1;0;1] [0;1] [0;1;1;1] 15000%N. Qed.
