(* SBC7_16570.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16570) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16570_00 : ~halts (TM_from_str "1RB1LG_1RC0LD_1LD1LF_0LA0RE_---1LF_0LA0RF_0LB1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC0RD_1RD1RF_0RA0LE_---1RF_0RA0LF_0RB1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1011 d1a=1 *)
Lemma sbc7_16570_01 : ~halts (TM_from_str "1RB1LG_1RC0LD_1LD1RE_1RF0LE_0RF1LF_0LA0RB_---0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [1] [1;0] [1] [0;0;1;1] [1;0;1;1] [1;0;1;0] [1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=0000 d1=0010 d1a=1 *)
Lemma sbc7_16570_02 : ~halts (TM_from_str "1RB1LG_1RC0LD_1RD0LE_1LC1RA_0LF0LC_1LD---_0RC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC0RD_1LD0RE_1RC1LA_0RF0RC_1RD---_0LC0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B E C [1] [0] [1] [0] [0;0;0;0] [0;0;1;0] [1;1;1;1] [1] [0;0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=0000 d1=0001 d1a=01 *)
Lemma sbc7_16570_03 : ~halts (TM_from_str "1RB1LG_1RC0LD_1RD0LE_1LC1RA_1LF0LC_1LD---_1RD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC0RD_1LD0RE_1RC1LA_1RF0RC_1RD---_1LD0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A C E [1] [0] [1] [0] [0;0;0;0] [0;0;0;1] [1;1;1;1] [0;1] [0;0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16570_04 : ~halts (TM_from_str "1RB1LG_1RC0LE_0RD0LA_1LE0RE_0LF1RC_1RC1LD_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC0RE_0LD0RA_1RE0LE_0RF1LC_1LC1RD_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat D F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=001001 d1=001011 d1a=- *)
Lemma sbc7_16570_05 : ~halts (TM_from_str "1RB1LG_1RC0LE_0RD0LG_0RE1LF_1LF1RB_0LG---_0LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F B C [1] [1] [0;0;1] [1] [0;0;1;0;0;1] [0;0;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_16570_06 : ~halts (TM_from_str "1RB1LG_1RC0LE_1LC1LD_1LE1LA_1RA0RF_0RB0LD_---1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC0RE_1RC1RD_1RE1RA_1LA0LF_0LB0RD_---1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F E [1] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_16570_07 : ~halts (TM_from_str "1RB1LG_1RC0LE_1LD0RA_0LG0LE_0LA1LF_1LE---_1RG0RC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G C A [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_16570_08 : ~halts (TM_from_str "1RB1LG_1RC0LE_1LD0RA_0LG0LE_1LF1LE_0LA---_1RG0RC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G C A [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=00111 d1=11111 d1a=11 *)
Lemma sbc7_16570_09 : ~halts (TM_from_str "1RB1LG_1RC0LE_1LD0RB_0RB1LE_1RD1LF_0LC1LA_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC0RE_1RD0LB_0LB1RE_1LD1RF_0RC1RA_---0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B F G [0] [1] [1;1;1] [1] [0;0;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=100 d1=101 d1a=- *)
Lemma sbc7_16570_10 : ~halts (TM_from_str "1RB1LG_1RC0LE_1LD0RF_---1LB_0RF0LB_1RG1RG_1RA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E A G [0] [1] [0] [1] [1;0;0] [1;0;1] [1;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16570_11 : ~halts (TM_from_str "1RB1LG_1RC0LE_1RD0RC_1LE0RF_1LB0LE_1RA---_1RD0RG") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E D A [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_16570_12 : ~halts (TM_from_str "1RB1LG_1RC0LF_0LD0LA_1RF0RE_0RD---_1LB1RB_1RB0LF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B D C [1] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16570_13 : ~halts (TM_from_str "1RB1LG_1RC0LF_0LD0LF_1LA0RE_1LF---_0LA0RA_0LB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC0RF_0RD0RF_1RA0LE_1RF---_0RA0LA_0RB1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B G F [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16570_14 : ~halts (TM_from_str "1RB1LG_1RC0LF_0LD0LF_1LB0RE_1LF---_0LA0RA_0LB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC0RF_0RD0RF_1RB0LE_1RF---_0RA0LA_0RB1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
