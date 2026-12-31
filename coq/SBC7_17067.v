(* SBC7_17067.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17067) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17067_00 : ~halts (TM_from_str "1RB1RE_1LC---_1RA0LD_1LC1RD_1RF1RF_0RC0RG_0LF0RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D F E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17067_01 : ~halts (TM_from_str "1RB1RE_1LC---_1RA0LD_1LC1RD_1RF1RF_0RC0RG_1RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D F E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17067_02 : ~halts (TM_from_str "1RB1RE_1LC---_1RA0LD_1LC1RD_1RF1RF_0RC0RG_1RE0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17067_03 : ~halts (TM_from_str "1RB1RE_1LC---_1RA0LD_1LC1RD_1RF1RG_0RC0RE_0LC0LF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17067_04 : ~halts (TM_from_str "1RB1RE_1LC---_1RA0LD_1LC1RD_1RF1RG_0RC0RE_0LG0LF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17067_05 : ~halts (TM_from_str "1RB1RE_1LC---_1RA0LD_1LC1RD_1RF1RG_0RC0RE_0RE0LF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17067_06 : ~halts (TM_from_str "1RB1RE_1LC---_1RA0LD_1LC1RD_1RF1RG_0RC0RE_1LD0LF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17067_07 : ~halts (TM_from_str "1RB1RE_1LC---_1RA0LD_1LC1RD_1RF1RG_0RC0RE_1RB0LF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17067_08 : ~halts (TM_from_str "1RB1RE_1LC---_1RA0LD_1LC1RD_1RF1RG_0RC0RE_1RD0LF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17067_09 : ~halts (TM_from_str "1RB1RE_1LC---_1RA0LD_1LC1RD_1RF1RG_1LC0RE_0RC0LF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17067_10 : ~halts (TM_from_str "1RB1RE_1LC---_1RA0LD_1LC1RF_1RF1RG_1LC0RE_0RC0LF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17067_11 : ~halts (TM_from_str "1RB1RE_1LC---_1RD1LC_0RA1LE_0RF0LC_1RC0RG_0RA0LF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17067_12 : ~halts (TM_from_str "1RB1RE_1LC---_1RF0LD_0LE0RD_0RF0LB_1RG0LA_1LE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC---_1LF0RD_0RE0LD_0LF0RB_1LG0RA_1RE0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G B D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17067_13 : ~halts (TM_from_str "1RB1RE_1LC---_1RF0LD_0LE0RF_0RF0LB_1RG0LA_1LE0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC---_1LF0RD_0RE0LF_0LF0RB_1LG0RA_1RE0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C E [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=10 d1=11 d1a=- *)
Lemma sbc7_17067_14 : ~halts (TM_from_str "1RB1RE_1LC---_1RF1LD_1RA0LE_1LC0RD_0RC0LG_1RC0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C F [0] [0] [0] [0] [1;0] [1;1] [0;0] (@nil Sym) [1;0] 15000%N. Qed.
