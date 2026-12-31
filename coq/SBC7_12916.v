(* SBC7_12916.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12916) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12916_00 : ~halts (TM_from_str "1RB---_1LC1RG_0LE0RD_0RB1LC_1RF0LF_0RB0LA_0RC1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12916_01 : ~halts (TM_from_str "1RB---_1LC1RG_0LE0RD_0RB1RC_1RD0LF_0RB0LA_0RC1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_12916_02 : ~halts (TM_from_str "1RB---_1LC1RG_0LE0RD_1RC0RB_0LF0RB_1LA1RC_1RD0LC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E C G [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12916_03 : ~halts (TM_from_str "1RB---_1LC1RG_0LF0RD_0RB0LE_0RB1RC_1RE0LE_0RC1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12916_04 : ~halts (TM_from_str "1RB---_1LC1RG_0LF0RD_0RB1RE_0LE0LD_1RD1RE_0RC1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12916_05 : ~halts (TM_from_str "1RB---_1LC1RG_1LE0RD_0RB0LB_1RF0RD_---0RB_0RC1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12916_06 : ~halts (TM_from_str "1RB---_1LC1RG_1RF1LD_0LE0RF_1RF0LF_0RB1LD_0RD1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12916_07 : ~halts (TM_from_str "1RB---_1RC0LB_0LD0RE_1RE1LB_1RF0LB_1LE0RG_0RC1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B F C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12916_08 : ~halts (TM_from_str "1RB---_1RC0LC_0LD0RD_1RF1LE_0LF1LA_0RG0LC_1LC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RC_0RD0LD_1LF1RE_0RF1RA_0LG0RC_1RC1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E C [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12916_09 : ~halts (TM_from_str "1RB---_1RC0LC_0RD0LC_1LE1RF_0LB0RC_0RE1RG_1LF1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_12916_10 : ~halts (TM_from_str "1RB---_1RC0LC_0RD0RA_1RE0LF_1RF1RA_0LG0LG_1LD1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B A [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_12916_11 : ~halts (TM_from_str "1RB---_1RC0LC_0RD0RA_1RE0LF_1RF1RA_1LD0LG_1LD1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B A [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_12916_12 : ~halts (TM_from_str "1RB---_1RC0LC_0RD0RA_1RE0LG_1LF1RA_1LD1RF_1LD0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B A [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_12916_13 : ~halts (TM_from_str "1RB---_1RC0LC_0RD0RA_1RE0LG_1RF1RA_1LD1RF_1LD0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B A [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12916_14 : ~halts (TM_from_str "1RB---_1RC0LC_0RD0RF_1LE0LG_0LB0RG_0LD---_0RA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
