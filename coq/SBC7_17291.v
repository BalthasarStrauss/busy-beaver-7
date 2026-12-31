(* SBC7_17291.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17291) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_17291_00 : ~halts (TM_from_str "1RB1RG_0RC1RG_0LD0RF_0RE0LG_1LF1LC_0LA1RB_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC1LG_0RD0LF_0LE0RG_1RF1RC_0RA1LB_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D E [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1000 d1a=- *)
Lemma sbc7_17291_01 : ~halts (TM_from_str "1RB1RG_0RC1RG_1LD---_0LE1RG_1LG1LF_0LC0RA_0RF0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F B [0] [0] [1;0] [0] [1;1;0;0] [1;0;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_17291_02 : ~halts (TM_from_str "1RB1RG_0RC1RG_1LD0RA_0LE0RC_0LF0LD_1RF1RB_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_17291_03 : ~halts (TM_from_str "1RB1RG_0RC1RG_1LD0RA_0LE0RC_0LF0LD_1RF1RG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G A [0] [1] [0;1] [1] [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_17291_04 : ~halts (TM_from_str "1RB1RG_0RC1RG_1LD1RA_0LE1RC_1RF0LF_1RC0LB_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G A [0] [1] [0;1] [1] [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17291_05 : ~halts (TM_from_str "1RB1RG_0RC1RG_1LD1RF_0LE0RB_1RB0LB_0RD0LA_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17291_06 : ~halts (TM_from_str "1RB1RG_0RC1RG_1RD---_1LE0RE_0RG0LF_0LA0LB_0LF0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_17291_07 : ~halts (TM_from_str "1RB1RG_0RC1RG_1RD1RA_1LE---_1RC0LF_1LB1LE_0RC1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C B [0] [0] [1;0] [0] [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=100110 d1=010110 d1a=01 *)
Lemma sbc7_17291_08 : ~halts (TM_from_str "1RB1RG_1LB0LC_0LD1RE_0LE0LE_1RF1RB_0RG0RB_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D A G [0] [0] [0;1;0] [0] [1;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17291_09 : ~halts (TM_from_str "1RB1RG_1LB0LC_0RD1RE_1LA0RE_0RF---_1LD1RC_0RF0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F D [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17291_10 : ~halts (TM_from_str "1RB1RG_1LB0LC_0RD1RE_1LA0RG_0RF---_1LD1RC_0RF0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F D [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1001 d1=1010 d1a=- *)
Lemma sbc7_17291_11 : ~halts (TM_from_str "1RB1RG_1LB0LC_1LD1RF_1LE0LC_1RF0RC_0RD0RA_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D D G [1] [0] [0;1] [0] [1;0;0;1] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17291_12 : ~halts (TM_from_str "1RB1RG_1LB0LC_1RD1LE_0RE---_0LA0RF_0LC1LD_0LG0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RB0RC_1LD1RE_0LE---_0RA0LF_0RC1RD_0RG0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=110100 d1=100100 d1a=1 *)
Lemma sbc7_17291_13 : ~halts (TM_from_str "1RB1RG_1LB0RC_0RD1LA_1RE0LE_0LF0RA_0LA1RF_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C A [0] [0] [0;0;1] [0] [1;1;0;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_17291_14 : ~halts (TM_from_str "1RB1RG_1LB1LC_0LD1LF_0LE1LD_1RF1RB_1RG---_1LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RB1RC_0RD1RF_0RE1RD_1LF1LB_1LG---_1RD0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A E D [0] [0] [1;0] [0] [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.
