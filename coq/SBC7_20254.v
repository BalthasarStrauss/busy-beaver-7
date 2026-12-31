(* SBC7_20254.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20254) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_20254_00 : ~halts (TM_from_str "1RB1RE_1RC---_1LD0RE_1RA0LE_0RG0LF_1LD1RF_0LA1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C G [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001111 d1=010011 d1a=- *)
Lemma sbc7_20254_01 : ~halts (TM_from_str "1RB1RE_1RC---_1LD1LE_0LA0LC_0RD1RF_0RE0RG_0RE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E D E [1] [0] [0;1;0] [0] [0;0;1;1;1;1] [0;1;0;0;1;1] [0;1;0;0;1;0] (@nil Sym) [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_20254_02 : ~halts (TM_from_str "1RB1RE_1RC---_1LD1RD_0RF0LE_0LG1LD_1RC0RB_1RA1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_20254_03 : ~halts (TM_from_str "1RB1RE_1RC---_1LD1RF_0LE1LE_0LG0RF_0RG0LC_0RA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E G C [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20254_04 : ~halts (TM_from_str "1RB1RE_1RC---_1RD1RG_1LE1LG_1LF0RA_0LC1RF_1LD0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC---_1LD1LG_1RE1RG_1RF0LA_0RC1LF_1RD0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F G D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=111110 d1=111111 d1a=- *)
Lemma sbc7_20254_05 : ~halts (TM_from_str "1RB1RE_1RC0LA_1LD1RG_---0LE_1RA0LF_1LA1LD_0RA0LF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F A B [0] [0] [0;1;0] [0] [1;1;1;1;1;0] [1;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=111110 d1=111111 d1a=- *)
Lemma sbc7_20254_06 : ~halts (TM_from_str "1RB1RE_1RC0LA_1LD1RG_---0LE_1RA0LF_1LA1LD_0RA1LA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F A B [0] [0] [0;1;0] [0] [1;1;1;1;1;0] [1;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_20254_07 : ~halts (TM_from_str "1RB1RE_1RC0LC_0LD0RA_1LE1RD_1RG1LF_---0RB_0LE1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C B [1] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20254_08 : ~halts (TM_from_str "1RB1RE_1RC0LC_0RD1LE_1LB1RF_0LB0RC_0RE1RG_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20254_09 : ~halts (TM_from_str "1RB1RE_1RC0LC_0RD1LE_1LE1RF_0LB0RC_0RE1RG_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_20254_10 : ~halts (TM_from_str "1RB1RE_1RC0LC_1LD0RE_1RA0LE_0RA0LF_0LG---_1LD0LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G A E [0] [0] [0;0;1] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_20254_11 : ~halts (TM_from_str "1RB1RE_1RC0LC_1LD0RE_1RA0LE_0RA0LF_0LG---_1LD1RC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G A E [0] [0] [0;0;1] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_20254_12 : ~halts (TM_from_str "1RB1RE_1RC0LC_1LD0RE_1RA0LE_0RA0LF_0LG---_1LD1RG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F B A [0] [1] [0;1;0] [1] [0;0;0;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] [0;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20254_13 : ~halts (TM_from_str "1RB1RE_1RC0LC_1LD0RF_0LB0LA_1LD---_1RG1RC_0RC0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_20254_14 : ~halts (TM_from_str "1RB1RE_1RC0LC_1LD0RG_---0RA_0LF0RA_1LG0LF_1RD1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC0RC_1RD0LG_---0LA_0RF0LA_1RG0RF_1LD1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F G [1] [0] [1;0] [0] [1;1;0;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.
