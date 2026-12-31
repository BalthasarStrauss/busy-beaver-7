(* SBC7_15104.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15104) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15104_00 : ~halts (TM_from_str "1RB0RG_0LC0RF_1RB1RD_1LC1LE_0RE0LD_1RA1LE_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15104_01 : ~halts (TM_from_str "1RB0RG_0LC0RF_1RB1RD_1LC1LE_1RE0LD_1RA0LB_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15104_02 : ~halts (TM_from_str "1RB0RG_0LC0RF_1RB1RD_1LE---_1LA0LE_1RA0LB_0RB0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=100010 d1=101010 d1a=101 *)
Lemma sbc7_15104_03 : ~halts (TM_from_str "1RB0RG_0LC0RF_1RD0LD_0RE0LB_1RF0RE_1LD0RA_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C A F [0] [0] [0;1;0;1] [0] [1;0;0;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1;0;1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_15104_04 : ~halts (TM_from_str "1RB0RG_0LC0RF_1RD0LD_0RE0LB_1RF0RE_1LD0RA_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C E A [0] [0] [0;1;0;1] [0] [0;0;1;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_15104_05 : ~halts (TM_from_str "1RB0RG_0LC0RF_1RD0RB_1LE---_1LA0LE_1RA0LB_0RB0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B A [0] [0] [1;0] [0] [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15104_06 : ~halts (TM_from_str "1RB0RG_0LC0RF_1RD0RB_1LE0LD_1RB0LD_1RA0LB_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15104_07 : ~halts (TM_from_str "1RB0RG_0LC0RF_1RD1RD_1LE---_1LA0LE_1RA0LB_0RB0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15104_08 : ~halts (TM_from_str "1RB0RG_0LC0RF_1RE0LD_1LC1LD_0RA1RF_1RC1RA_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_15104_09 : ~halts (TM_from_str "1RB0RG_0LC0RF_1RE0RD_1LB0LG_0LE1LF_1RA0LB_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC0LF_1LE0LD_1RB0RG_0RE1RF_1LA0RB_1LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C C B [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_15104_10 : ~halts (TM_from_str "1RB0RG_0LC0RF_1RE0RD_1LB0RE_0LE1LF_1RA0LB_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC0LF_1LE0LD_1RB0LE_0RE1RF_1LA0RB_1LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C C B [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15104_11 : ~halts (TM_from_str "1RB0RG_0LC0RF_1RF1RD_1LE0LD_1RB0LD_1RA0LG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=000010 d1=110010 d1a=11 *)
Lemma sbc7_15104_12 : ~halts (TM_from_str "1RB0RG_0LC0RF_1RG1RD_1LE0LA_0RF0LD_0RA0LB_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A G [1] [0] [0;1] [0] [0;0;0;0;1;0] [1;1;0;0;1;0] [0;1;0;1;0;1] [1;1] [0;0;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_15104_13 : ~halts (TM_from_str "1RB0RG_0LC0RG_0RD1LD_1RE---_1LC0LF_0LB1LA_0RF1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC0LG_0LD1RD_1LE---_1RC0RF_0RB1RA_0LF1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F B D [0] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_15104_14 : ~halts (TM_from_str "1RB0RG_0LC0RG_1LD1LC_0LE0LA_0LF0LF_0RG---_1RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC0LG_1RD1RC_0RE0RA_0RF0RF_0LG---_1LA0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A A C [1] [0] [0;1] [0] [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.
