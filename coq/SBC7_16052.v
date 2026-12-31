(* SBC7_16052.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16052) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16052_00 : ~halts (TM_from_str "1RB1LE_0RC0LD_1LD1RF_0LA1RG_0LB0RC_0RC1RC_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RD_1RD1LF_0RA1LG_0RB0LC_0LC1LC_---0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16052_01 : ~halts (TM_from_str "1RB1LE_0RC0LD_1LD1RF_0LA1RG_0LB0RC_1LD1LG_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RD_1RD1LF_0RA1LG_0RB0LC_1RD1RG_---0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_16052_02 : ~halts (TM_from_str "1RB1LE_0RC0LD_1LD1RF_0RA0LE_0LA1RD_1RG---_0LE0RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E F B [1] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_16052_03 : ~halts (TM_from_str "1RB1LE_0RC0LD_1LD1RF_0RA0LE_0LA1RD_1RG---_1LE0RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E F B [1] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_16052_04 : ~halts (TM_from_str "1RB1LE_0RC0LD_1LD1RF_0RA0LE_0LA1RG_1RD---_0RB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E F B [1] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_16052_05 : ~halts (TM_from_str "1RB1LE_0RC0LD_1LD1RF_0RA0LE_0LA1RG_1RD---_0RB1RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E F B [1] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16052_06 : ~halts (TM_from_str "1RB1LE_0RC0LD_1LD1RG_0LA---_0RF0RC_0LB1LF_0RC1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RD_1RD1LG_0RA---_0LF0LC_0RB1RF_0LC1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=000001 d1=001001 d1a=001 *)
Lemma sbc7_16052_07 : ~halts (TM_from_str "1RB1LE_0RC0LD_1RD0LA_0LA0LF_1LF---_0RB0RG_1RF0RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E F C [1] [1] [0;0;1] [1] [0;0;0;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] [0;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_16052_08 : ~halts (TM_from_str "1RB1LE_0RC0LD_1RD0LA_1LE0LA_0RG0LF_1LC---_0RB1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C C B [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=000001 d1=001001 d1a=001 *)
Lemma sbc7_16052_09 : ~halts (TM_from_str "1RB1LE_0RC0LD_1RD0RE_0LA0LF_1LF---_0RB0RG_1RF0RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E F E [1] [1] [0;0;1] [1] [0;0;0;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] [0;0;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_16052_10 : ~halts (TM_from_str "1RB1LE_0RC0LD_1RD1LG_0RE1RF_1LF0RF_0LC0LB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RD_1LD1RG_0LE1LF_1RF0LF_0RC0RB_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E A F [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_16052_11 : ~halts (TM_from_str "1RB1LE_0RC0LD_1RD1RB_1LA1LE_0LF0RC_0LA1LG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RD_1LD1LB_1RA1RE_0RF0LC_0RA1RG_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [1] [1;0] [1] [1;0;1;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=100 d1=110 d1a=- *)
Lemma sbc7_16052_12 : ~halts (TM_from_str "1RB1LE_0RC0LD_1RD1RF_1LA0RB_1RC1LD_---1RG_1RC0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G C [1] [1] [1;1] [1] [1;0;0] [1;1;0] [1;1;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16052_13 : ~halts (TM_from_str "1RB1LE_0RC0LD_1RD1RF_1LE0RB_0LA0LF_0RD0RG_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F B [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16052_14 : ~halts (TM_from_str "1RB1LE_0RC0LD_1RD1RF_1LE0RB_0LA0LF_0RD1RG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
