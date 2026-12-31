(* SBC7_13373.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13373) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_13373_00 : ~halts (TM_from_str "1RB0LC_0LA0RG_0LD1LC_1RE1RF_0RA---_1RA0RG_1RF0RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C G F [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13373_01 : ~halts (TM_from_str "1RB0LC_0LA0RG_0RD1LB_1LE1RF_0LF---_1RC0RB_---0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13373_02 : ~halts (TM_from_str "1RB0LC_0LA0RG_0RD1LE_1LE1RF_0LF1LD_1RC0RB_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=0111 d1a=011 *)
Lemma sbc7_13373_03 : ~halts (TM_from_str "1RB0LC_0LA0RG_0RD1RC_1LE0RG_0LF---_1RA0LA_1RC0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C G [0] [1] [0;1] [1] [1;0;0;1] [0;1;1;1] [0;1;0;1] [0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=0111 d1a=011 *)
Lemma sbc7_13373_04 : ~halts (TM_from_str "1RB0LC_0LA0RG_0RD1RC_1LE0RG_0LF---_1RA0LA_1RC1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C G [0] [1] [0;1] [1] [1;0;0;1] [0;1;1;1] [0;1;0;1] [0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_13373_05 : ~halts (TM_from_str "1RB0LC_0LA0RG_1RD1LB_0RE0RB_0RF0RD_1LB1RC_---1LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C E D [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=100110 d1=010110 d1a=01 *)
Lemma sbc7_13373_06 : ~halts (TM_from_str "1RB0LC_0LA0RG_1RD1RF_0RE---_0RF0RG_1LB1RC_1RE0LF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A F E [0] [0] [1;0;0] [0] [1;0;0;1;1;0] [0;1;0;1;1;0] [1;0;0;1;0;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13373_07 : ~halts (TM_from_str "1RB0LC_0LA1LA_1RD0LD_0RE0LF_1LA1RC_0RE0RG_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13373_08 : ~halts (TM_from_str "1RB0LC_0LA1LB_0LD---_1RE1LF_0RF0RB_1LG0RG_0LD1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA1RB_0RD---_1LE1RF_0LF0LB_1RG0LG_0RD1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat G F C [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=011010 d1=111010 d1a=1 *)
Lemma sbc7_13373_09 : ~halts (TM_from_str "1RB0LC_0LA1LB_1RD1LB_0RE0RD_1RF---_1LG0RG_1RC0LA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C E C [0] [0] [0;1;0] [0] [0;1;1;0;1;0] [1;1;1;0;1;0] [0;1;0;0;1;0] [1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_13373_10 : ~halts (TM_from_str "1RB0LC_0LA1LC_1LA0LD_1LE0RA_0RF---_1LB0RG_1RF1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA1RC_1RA0RD_1RE0LA_0LF---_1RB0LG_1LF1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat G C A [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13373_11 : ~halts (TM_from_str "1RB0LC_0LA1LC_1LA1RD_1LA1RE_1RF0RG_0RA0RE_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13373_12 : ~halts (TM_from_str "1RB0LC_0LA1LC_1LD---_0LE0RB_1RE1RF_0RA0RG_1RF0RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F E [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_13373_13 : ~halts (TM_from_str "1RB0LC_0LA1LD_0LD1LC_1RE1RF_0RA---_1RA0RG_1RD0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G F [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_13373_14 : ~halts (TM_from_str "1RB0LC_0LA1LD_1LA1RC_1RE1RD_0RA0RF_1RE0RG_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C F B [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0;0] 15000%N. Qed.
