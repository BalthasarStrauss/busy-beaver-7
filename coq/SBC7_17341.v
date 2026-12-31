(* SBC7_17341.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17341) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17341_00 : ~halts (TM_from_str "1RB1RG_1RC0RA_1RD1RG_1RE0LD_0LF---_0LA1LF_0RD0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_17341_01 : ~halts (TM_from_str "1RB1RG_1RC0RB_0LD---_1RF0LE_1LG1LD_1RA0RC_0RF1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [0] [0] [1;0] [0] [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_17341_02 : ~halts (TM_from_str "1RB1RG_1RC0RB_0LD---_1RF0LE_1LG1LD_1RA1RF_0RF1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [0] [0] [1;0] [0] [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_17341_03 : ~halts (TM_from_str "1RB1RG_1RC0RB_1LD0LA_0LG0LE_1RB1LF_0RF0LC_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E B [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0100 d1=1011 d1a=1011 *)
Lemma sbc7_17341_04 : ~halts (TM_from_str "1RB1RG_1RC0RB_1LD0LE_1RF0LC_0LB0RF_0RA1RF_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C C B [0] [1] [1;0] [1] [0;1;0;0] [1;0;1;1] [1;0;1;0] [1;0;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_17341_05 : ~halts (TM_from_str "1RB1RG_1RC0RB_1LD0RA_1RB0LE_1RB1LF_0RA0LC_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B A [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_17341_06 : ~halts (TM_from_str "1RB1RG_1RC0RB_1LD0RE_0LF0LE_1RB1LF_0RA0LC_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E B [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17341_07 : ~halts (TM_from_str "1RB1RG_1RC0RB_1LD1LE_1RF0LC_0LD0RF_0RD0RA_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A B [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17341_08 : ~halts (TM_from_str "1RB1RG_1RC0RB_1LD1LE_1RF0LC_0LD0RF_0RD0RA_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17341_09 : ~halts (TM_from_str "1RB1RG_1RC0RB_1RD1RF_1RE1LA_1LC---_1LB0LD_0RF1LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G C B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17341_10 : ~halts (TM_from_str "1RB1RG_1RC0RC_0LD1RG_1RE0LB_1LF---_0LA1LF_0RD0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_17341_11 : ~halts (TM_from_str "1RB1RG_1RC0RC_1LD0RA_1LE0LD_0LA0LF_1LC0LE_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC0LC_1RD0LA_1RE0RD_0RA0RF_1RC0RE_1LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C D F [1] [0] [1;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=101100 d1=101101 d1a=- *)
Lemma sbc7_17341_12 : ~halts (TM_from_str "1RB1RG_1RC0RC_1LD0RE_1RC1LE_1RA0LF_1LD1LF_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E C G [1] [0] [1;0;1] [0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1;0;1;1;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17341_13 : ~halts (TM_from_str "1RB1RG_1RC0RC_1RD1RD_0RE0RB_1RF0LF_0LA1RG_1LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D C [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17341_14 : ~halts (TM_from_str "1RB1RG_1RC0RC_1RD1RE_0LE0RA_0LA0RF_1LD---_0LE0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E D G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.
