(* SBC7_12811.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12811) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12811_00 : ~halts (TM_from_str "1RB0LA_1LC1RE_1LA1RD_0LA0RB_---0RF_1RG0RD_0LC1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B F [0] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12811_01 : ~halts (TM_from_str "1RB0LA_1LC1RE_1LA1RD_0LA0RB_---0RF_1RG0RD_1LG1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B F [0] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12811_02 : ~halts (TM_from_str "1RB0LA_1LC1RF_0LE0RD_0RB0LD_1RD0LA_0RC0RG_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_12811_03 : ~halts (TM_from_str "1RB0LA_1LC1RG_0LF0RD_0RC0LE_0RB---_1RE0LG_1RD0LA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A D G [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_12811_04 : ~halts (TM_from_str "1RB0LA_1RC---_1RD1LD_1LE0RG_0LF1LE_0LG0LD_1LB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1LC---_1LD1RD_1RE0LG_0RF1RE_0RG0RD_1RB0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E F [1] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=011011 d1=111011 d1a=1 *)
Lemma sbc7_12811_05 : ~halts (TM_from_str "1RB0LA_1RC0RA_1LD0RF_0RA0LE_0RG0LF_1RA1LE_---0LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F B A [0] [1] [0;1;0] [1] [0;1;1;0;1;1] [1;1;1;0;1;1] [0;1;0;0;1;0] [1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=0010 d1=0110 d1a=01 *)
Lemma sbc7_12811_06 : ~halts (TM_from_str "1RB0LA_1RC1LF_1RD0LE_1LE0RC_1RA0LF_0RE0LG_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1LC1RF_1LD0RE_1RE0LC_1LA0RF_0LE0RG_---1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C G F [1] [0] [1] [0] [0;0;1;0] [0;1;1;0] [1;1;1;1] [0;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=001 d1=101 d1a=1 *)
Lemma sbc7_12811_07 : ~halts (TM_from_str "1RB0LA_1RC1RB_1RD1LE_1LC0RA_0LD0LF_1LG0LC_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1LC1LB_1LD1RE_1RC0LA_0RD0RF_1RG0RC_---0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A E C [0] [1] [1] [1] [0;0;1] [1;0;1] [1;1;1] [1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=010011 d1=011011 d1a=011 *)
Lemma sbc7_12811_08 : ~halts (TM_from_str "1RB0LA_1RC1RE_1LD0RD_---1LE_0RG0LF_1RF0LB_0RB1RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B A B [0] [1] [0;1;1] [1] [0;1;0;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_12811_09 : ~halts (TM_from_str "1RB0LB_0LC---_1LE0LD_1RA1LC_1RF0RD_0RA1RG_1RF0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E G F [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_12811_10 : ~halts (TM_from_str "1RB0LB_0LC---_1RD1RD_0RE0RG_0RF0RD_0LG1RC_1LF0LA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A E D [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12811_11 : ~halts (TM_from_str "1RB0LB_0LC---_1RF1LD_1LE0RE_0LC1RG_0RD0RB_0LF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC---_1LF1RD_1RE0LE_0RC1LG_0LD0LB_0RF0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12811_12 : ~halts (TM_from_str "1RB0LB_0LC---_1RG1RD_1LE0LG_0LF1LE_1RF1RG_0RA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E G D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_12811_13 : ~halts (TM_from_str "1RB0LB_0LC0LD_0RD1RD_0RE1LG_1LF1RA_0LA0RC_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D A [0] [0] [0;1] [0] [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12811_14 : ~halts (TM_from_str "1RB0LB_0LC0LD_1LG0RD_0LE1LF_1RF1LC_0RC---_0LE1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0RD_1RG0LD_0RE1RF_1LF1RC_0LC---_0RE1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
