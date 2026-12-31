(* SBC7_20230.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20230) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20230_00 : ~halts (TM_from_str "1RB1RE_1LC---_1LF1RD_1RG0LE_0RC1LF_0LD0RA_0RA1LG") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E E D [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20230_01 : ~halts (TM_from_str "1RB1RE_1LC---_1LF1RD_1RG0LE_0RC1LF_0LD0RG_0RA1LG") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E E D [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20230_02 : ~halts (TM_from_str "1RB1RE_1LC---_1LG1RD_1RE0LE_0RC0RF_0LC0RE_0LD1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20230_03 : ~halts (TM_from_str "1RB1RE_1LC---_1RA0LD_0RE1RF_1LF1RE_0RG0RD_0LC0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20230_04 : ~halts (TM_from_str "1RB1RE_1LC---_1RA0LD_1LC1RB_1RF0RG_0RC0RE_0LE1RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20230_05 : ~halts (TM_from_str "1RB1RE_1LC---_1RA0LD_1LC1RB_1RF1RG_0LE0RE_0RC0LF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20230_06 : ~halts (TM_from_str "1RB1RE_1LC---_1RA0LD_1LC1RB_1RF1RG_0RC0RE_0RA0LF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20230_07 : ~halts (TM_from_str "1RB1RE_1LC---_1RA0LD_1LC1RB_1RF1RG_0RC0RE_0RC0LF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20230_08 : ~halts (TM_from_str "1RB1RE_1LC---_1RA0LD_1LC1RD_1RF0RG_0RC0RE_0LE1RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20230_09 : ~halts (TM_from_str "1RB1RE_1LC---_1RA0LD_1LC1RD_1RF1RG_0LE0RE_0RC0LF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20230_10 : ~halts (TM_from_str "1RB1RE_1LC---_1RA0LD_1LC1RD_1RF1RG_0RC0RE_0RA0LF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20230_11 : ~halts (TM_from_str "1RB1RE_1LC---_1RA0LD_1LC1RD_1RF1RG_0RC0RE_0RC0LF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20230_12 : ~halts (TM_from_str "1RB1RE_1LC---_1RB0RD_0RG1LE_0LF0RC_1RD0LA_1RE1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=110 d1=111 d1a=1 *)
Lemma sbc7_20230_13 : ~halts (TM_from_str "1RB1RE_1LC0LA_0LE0LD_1RE1LB_1LD0RF_0RG1RA_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0RA_0RE0RD_1LE1RB_1RD0LF_0LG1LA_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F D C [0] [0] [1] [0] [1;1;0] [1;1;1] [1;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=100101 d1=101101 d1a=- *)
Lemma sbc7_20230_14 : ~halts (TM_from_str "1RB1RE_1LC0LB_1LD1LB_1RE1RF_---0RF_1RG1RG_1RA0RG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B E G [1] [1] [1;0;1] [1] [1;0;0;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] (@nil Sym) [0;1;0;1] 15000%N. Qed.
