(* SBC7_17280.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17280) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17280_00 : ~halts (TM_from_str "1RB1RG_0RC0RE_0RD1LG_0LE---_0LE1LF_1LB0LE_1RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B G A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17280_01 : ~halts (TM_from_str "1RB1RG_0RC0RE_0RD1LG_0RE---_0LE1LF_1LB0LE_1RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B G A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17280_02 : ~halts (TM_from_str "1RB1RG_0RC0RE_1RD1LG_0LB---_0LE1LF_1LB0LE_1RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B G A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=1011 d1=1111 d1a=1 *)
Lemma sbc7_17280_03 : ~halts (TM_from_str "1RB1RG_0RC0RF_0LD---_1LD0LE_1LF0RC_1RG1RF_0RE1RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D A F [1] [1] [0;1] [1] [1;0;1;1] [1;1;1;1] [0;1;0;1] [1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_17280_04 : ~halts (TM_from_str "1RB1RG_0RC0RF_0LD1LC_1LE0RA_1RB0LF_1LD0LG_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC0LF_0RD1RC_1RE0LA_1LB0RF_1RD0RG_1LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [1;1;1;0] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=011110 d1=011010 d1a=- *)
Lemma sbc7_17280_05 : ~halts (TM_from_str "1RB1RG_0RC0RF_1LB0LD_1LE0RE_0LF0LC_0RG1RB_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B G A [1] [0] [0;1;0] [0] [0;1;1;1;1;0] [0;1;1;0;1;0] [0;1;0;0;1;0] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=011110 d1=011010 d1a=- *)
Lemma sbc7_17280_06 : ~halts (TM_from_str "1RB1RG_0RC0RF_1LB0LD_1LE0RG_0LF0LC_0RG1RB_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B G A [1] [0] [0;1;0] [0] [0;1;1;1;1;0] [0;1;1;0;1;0] [0;1;0;0;1;0] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17280_07 : ~halts (TM_from_str "1RB1RG_0RC0RF_1LC0LD_1RE1RC_0LF0RA_0RE1LD_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17280_08 : ~halts (TM_from_str "1RB1RG_0RC0RF_1LC0LD_1RE1RC_0LF0RA_0RE1LD_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=0001 d1=1011 d1a=101 *)
Lemma sbc7_17280_09 : ~halts (TM_from_str "1RB1RG_0RC0RF_1LD0LC_0LE1LD_1LA1RC_1RA0RA_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D G A [1] [1] [1] [1] [0;0;0;1] [1;0;1;1] [1;1;1;1] [1;0;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_17280_10 : ~halts (TM_from_str "1RB1RG_0RC0RF_1LD1RA_0LE---_1LG0LF_0RC1RD_0RC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_17280_11 : ~halts (TM_from_str "1RB1RG_0RC0RF_1LD1RA_0LE---_1RB0LF_0RC0LG_0RC0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_17280_12 : ~halts (TM_from_str "1RB1RG_0RC0RF_1LD1RA_0LE---_1RG0LF_0RC0LG_0RC0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1101 d1=1111 d1a=- *)
Lemma sbc7_17280_13 : ~halts (TM_from_str "1RB1RG_0RC0RF_1LD1RA_0LE0LE_0LB1LF_0LA0RD_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F F A [1] [0] [0;1] [0] [1;1;0;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_17280_14 : ~halts (TM_from_str "1RB1RG_0RC0RF_1LD1RA_0LE0LE_1LB0LF_0RC1RB_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E C B [0] [0] [1;0] [0] [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.
