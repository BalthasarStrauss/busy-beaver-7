(* SBC7_13901.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13901) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=111010 d1=111011 d1a=- *)
Lemma sbc7_13901_00 : ~halts (TM_from_str "1RB0LE_0RC0RA_1LD1RE_0LA0LG_1RA0RF_0LC---_1RG1RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D A E [1] [0] [0;0;1] [0] [1;1;1;0;1;0] [1;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=111010 d1=111011 d1a=- *)
Lemma sbc7_13901_01 : ~halts (TM_from_str "1RB0LE_0RC0RA_1LD1RE_0LA1LG_1RA0RF_0LC---_0RG1RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D A E [1] [0] [0;0;1] [0] [1;1;1;0;1;0] [1;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_13901_02 : ~halts (TM_from_str "1RB0LE_0RC0RA_1LD1RG_1RA---_1LG1LF_0LA1LE_0LB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LA_1RD1LG_1LA---_1RG1RF_0RA1RE_0RB1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D E [1] [1] [0;1] [1] [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=- *)
Lemma sbc7_13901_03 : ~halts (TM_from_str "1RB0LE_0RC0RA_1RD0LD_1LE---_1RF1LB_0RB1LG_1RB1LF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F B A [1] [0] [1] [0] [1;0] [1;1] [1;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_13901_04 : ~halts (TM_from_str "1RB0LE_0RC0RA_1RD0RG_1LE0LB_1RC0LF_0LD0LD_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E G A [1] [0] [0;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13901_05 : ~halts (TM_from_str "1RB0LE_0RC0RA_1RD1LE_1LC1RA_0RF1LE_0RG0LD_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13901_06 : ~halts (TM_from_str "1RB0LE_0RC0RA_1RD1LE_1LC1RA_0RF1LE_1RG0LD_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13901_07 : ~halts (TM_from_str "1RB0LE_0RC0RB_0LD0LG_1RE1LF_0RF0LD_1LC0LA_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LB_0RD0RG_1LE1RF_0LF0RD_1RC0RA_1RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D A [0] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_13901_08 : ~halts (TM_from_str "1RB0LE_0RC0RB_0RD1LF_0LE0RG_1LB1LD_1LC1LB_---1RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B B A [1] [0] [0;1] [0] [1;1;0;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_13901_09 : ~halts (TM_from_str "1RB0LE_0RC0RB_0RD1LF_0LE0RG_1LB1LD_1LC1LF_---1RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B B A [1] [0] [0;1] [0] [1;1;0;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_13901_10 : ~halts (TM_from_str "1RB0LE_0RC0RB_1LC1RD_0RF0RA_1RF---_1LG0RF_0LC0LA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A C F [0] [0] [1;0;1;0] [0] [0;0;1;0;1;0] [1;0;1;0;1;0] [1;0;1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_13901_11 : ~halts (TM_from_str "1RB0LE_0RC0RB_1LD0RD_1RC1RA_0RD1LF_1LG---_0LA0LA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [1;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;1;0;1;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_13901_12 : ~halts (TM_from_str "1RB0LE_0RC0RB_1LD0RF_0LA0LG_0RF1LC_1LC1RA_---1RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [1;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;1;0;1;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_13901_13 : ~halts (TM_from_str "1RB0LE_0RC0RB_1LD0RF_0LA1LF_0RF1LC_1LG1RA_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [1;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;1;0;1;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_13901_14 : ~halts (TM_from_str "1RB0LE_0RC0RB_1LD0RF_0LA1LF_0RF1LC_1LG1RA_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D F B [1] [0] [1;0;1] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [1;0;1;1;0;1] [0;1] [0;1;1;0] 15000%N. Qed.
