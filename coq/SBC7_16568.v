(* SBC7_16568.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16568) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16568_00 : ~halts (TM_from_str "1RB1LG_1RC---_1LD1LF_0RC0LE_0LA1RF_0LA0RF_0LD1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC---_1RD1RF_0LC0RE_0RA1LF_0RA0LF_0RD1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F G E [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_16568_01 : ~halts (TM_from_str "1RB1LG_1RC---_1RD0LD_1LE0RF_0LA0RF_0RB1LE_0RC1RG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C D [0] [1] [1;0;0] [1] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=011111 d1=011011 d1a=- *)
Lemma sbc7_16568_02 : ~halts (TM_from_str "1RB1LG_1RC---_1RD0RB_0RE1LE_1LF0RG_0LG0LE_0LA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F G F [1] [0] [0;0;1] [0] [0;1;1;1;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=0101 d1=1111 d1a=111 *)
Lemma sbc7_16568_03 : ~halts (TM_from_str "1RB1LG_1RC---_1RD0RD_1RE1RC_1RF0LA_0LE0RA_1LF0LA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F C D [1] [1] [1] [1] [0;1;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_16568_04 : ~halts (TM_from_str "1RB1LG_1RC0LB_1LD0RA_0LG1LE_0LA0LF_0RA---_1RG0RC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G C A [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16568_05 : ~halts (TM_from_str "1RB1LG_1RC0LC_0RD0LC_1LE1RF_0LB0RG_1RA---_0RD0RE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_16568_06 : ~halts (TM_from_str "1RB1LG_1RC0LC_0RD0RA_1RE0LF_1RF1RA_1LD1LC_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B A [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16568_07 : ~halts (TM_from_str "1RB1LG_1RC0LC_0RD1RE_1LE1RD_0LB1RF_---1RA_0RD0RG") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16568_08 : ~halts (TM_from_str "1RB1LG_1RC0LC_0RD1RE_1LE1RF_0LB---_1LA1RA_0RD0RG") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16568_09 : ~halts (TM_from_str "1RB1LG_1RC0LC_0RD1RE_1LE1RF_0LB---_1LD1RA_0RD0RG") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16568_10 : ~halts (TM_from_str "1RB1LG_1RC0LC_0RD1RE_1LE1RF_0LB---_1RA1LC_0RF0RG") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C F G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16568_11 : ~halts (TM_from_str "1RB1LG_1RC0LC_0RD1RE_1LE1RF_0LB---_1RA1RF_0RF0RG") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C F G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16568_12 : ~halts (TM_from_str "1RB1LG_1RC0LC_0RD1RE_1LE1RF_0LB1RA_1LC---_0RD0RG") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1011 d1a=1 *)
Lemma sbc7_16568_13 : ~halts (TM_from_str "1RB1LG_1RC0LC_1LD1RE_---0LE_0RF1LF_0LA0RB_0LE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [1] [1;0] [1] [0;0;1;1] [1;0;1;1] [1;0;1;0] [1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1011 d1a=1 *)
Lemma sbc7_16568_14 : ~halts (TM_from_str "1RB1LG_1RC0LC_1LD1RE_---0LE_0RF1LF_0LA0RB_1LC1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [1] [1;0] [1] [0;0;1;1] [1;0;1;1] [1;0;1;0] [1] [0;1;1] 15000%N. Qed.
