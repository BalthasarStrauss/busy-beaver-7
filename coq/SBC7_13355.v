(* SBC7_13355.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13355) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_13355_00 : ~halts (TM_from_str "1RB0LB_1RC1RF_0LD1LB_---1LE_1LA0RF_0RD0RG_1RC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B B C [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;0;1;0;0;1] [1;1;0;1;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13355_01 : ~halts (TM_from_str "1RB0LB_1RC1RF_0RD---_1LE1RG_0LB0RC_0LG1RA_0RE1LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G C [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13355_02 : ~halts (TM_from_str "1RB0LB_1RC1RF_1LD0LE_0RF0LA_1RD0RE_0LA0RG_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_13355_03 : ~halts (TM_from_str "1RB0LB_1RC1RF_1RD---_0RE0LG_1LA1RB_1LA0RD_0RD0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B F E [0] [1] [1;1] [1] [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_13355_04 : ~halts (TM_from_str "1RB0LB_1RC1RF_1RD---_0RE0LG_1LA1RB_1LA0RD_1LB0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B F E [0] [1] [1;1] [1] [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_13355_05 : ~halts (TM_from_str "1RB0LB_1RC1RG_0LC1LD_1RF0LE_0LB0RD_---0RA_1LA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC1LG_0RC1RD_1LF0RE_0RB0LD_---0LA_1RA0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B E [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_13355_06 : ~halts (TM_from_str "1RB0LB_1RC1RG_0LD0RF_---1LE_1LA0RC_1RC0RA_0RD0RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B B C [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;0;1;0;0;1] [1;1;0;1;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_13355_07 : ~halts (TM_from_str "1RB0LB_1RC1RG_0RD0RA_0LE0LF_1LD---_1LB1LC_0RC0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B C [0] [1] [1;0] [1] [0;0;1;1] [0;1;1;1] [1;0;1;0] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_13355_08 : ~halts (TM_from_str "1RB0LB_1RC1RG_0RD0RA_0LE0LF_1LD---_1LB1LC_0RC1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A G [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=101110 d1=111110 d1a=11 *)
Lemma sbc7_13355_09 : ~halts (TM_from_str "1RB0LB_1RC1RG_0RD0RB_1RE1RA_0LF---_0RG0LG_1LF0LA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G D C [0] [0] [1;0;0] [0] [1;0;1;1;1;0] [1;1;1;1;1;0] [1;0;0;1;0;0] [1;1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13355_10 : ~halts (TM_from_str "1RB0LB_1RC1RG_1LD0LE_0RF0LA_1RD0RE_0LA0RB_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13355_11 : ~halts (TM_from_str "1RB0LB_1RC1RG_1LD0LF_1RA0RE_1RC1LF_0LA0RD_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_13355_12 : ~halts (TM_from_str "1RB0LB_1RC1RG_1LD0RA_0LF0LE_0RF0LC_1RF0RC_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C A [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13355_13 : ~halts (TM_from_str "1RB0LB_1RC1RG_1LD1LE_0RG0LA_1RC0RF_---1RD_0LA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C G [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13355_14 : ~halts (TM_from_str "1RB0LC_0LA---_0LD0RE_1LE1LB_1RF1LC_0RG0RF_1LC1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA---_0RD0LE_1RE1RB_1LF1RC_0LG0LF_1RC1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat G D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
