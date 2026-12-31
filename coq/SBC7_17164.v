(* SBC7_17164.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17164) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17164_00 : ~halts (TM_from_str "1RB1RF_0RC0RA_1RD1RA_1LE1RD_1RC0LD_0RG0LB_---1RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=101110 d1=111110 d1a=11 *)
Lemma sbc7_17164_01 : ~halts (TM_from_str "1RB1RF_0RC0RA_1RD1RG_0LE---_0RF0LF_1LE0LG_1RA0LA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F C B [0] [0] [1;0;0] [0] [1;0;1;1;1;0] [1;1;1;1;1;0] [1;0;0;1;0;0] [1;1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_17164_02 : ~halts (TM_from_str "1RB1RF_0RC0RB_1LD1RA_0LE---_1LF0LF_0RC0RG_0LC1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_17164_03 : ~halts (TM_from_str "1RB1RF_0RC0RB_1LD1RA_0LE---_1LG0LF_0RC1RD_0RC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1010 d1a=- *)
Lemma sbc7_17164_04 : ~halts (TM_from_str "1RB1RF_0RC0RB_1LD1RA_0LE---_1LG0LF_0RC1RD_1RB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [0] [1] [1;0] [1] [1;0;0;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_17164_05 : ~halts (TM_from_str "1RB1RF_0RC0RB_1LD1RA_0LE0LA_0LG0RF_0LE---_1RC0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_17164_06 : ~halts (TM_from_str "1RB1RF_0RC0RB_1RD1RA_1RE1LG_0LA0LG_0LG---_0RD1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A B [1] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_17164_07 : ~halts (TM_from_str "1RB1RF_0RC0RC_0RD1RC_1LE0RG_1LA---_0RD0LF_0RA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat A D A [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_17164_08 : ~halts (TM_from_str "1RB1RF_0RC0RC_0RD1RF_1LE0RG_1LA---_0RD0LF_0RA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat A D A [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17164_09 : ~halts (TM_from_str "1RB1RF_0RC0RC_1LD0RF_1RE0LD_0LA1RC_0RG---_0LC1RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D G C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_17164_10 : ~halts (TM_from_str "1RB1RF_0RC0RD_0LD0LD_1LE1RG_1LA0LE_---1LC_0LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC0LD_0RD0RD_1RE1LG_1RA0RE_---1RC_0RG0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17164_11 : ~halts (TM_from_str "1RB1RF_0RC0RD_0LD1LC_0RE1LG_0LF0RA_1LG---_1RE0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G A D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17164_12 : ~halts (TM_from_str "1RB1RF_0RC0RD_0LD1LC_0RE1LG_1LF0RA_1LG---_1RE0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G A D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17164_13 : ~halts (TM_from_str "1RB1RF_0RC0RD_0RD---_1LE1RF_1LA0RC_0RE0LG_0RD0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D E [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17164_14 : ~halts (TM_from_str "1RB1RF_0RC0RD_0RD0LC_1LE1RF_1LA0RG_0RE0LC_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D E [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
