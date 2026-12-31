(* SBC7_14580.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14580) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14580_00 : ~halts (TM_from_str "1RB0RB_1LC1RG_1RE0LD_1LC1RD_0LD1RF_1RG---_0RC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G B [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14580_01 : ~halts (TM_from_str "1RB0RB_1LC1RG_1RE0LD_1LC1RD_1LC0RF_1LA---_0RC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G B [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14580_02 : ~halts (TM_from_str "1RB0RB_1LC1RG_1RE0LD_1LC1RD_1LC1RF_1RG---_0RC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G B [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14580_03 : ~halts (TM_from_str "1RB0RB_1LC1RG_1RE0LD_1LC1RD_1LD0RF_1LA---_0RC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G B [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14580_04 : ~halts (TM_from_str "1RB0RB_1LC1RG_1RE0LD_1LC1RD_1LD1RF_1RG---_0RC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G B [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14580_05 : ~halts (TM_from_str "1RB0RB_1LC1RG_1RE0LD_1LC1RD_1RB0RF_1LA---_0RC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G B [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14580_06 : ~halts (TM_from_str "1RB0RB_1LC1RG_1RE0LD_1LC1RD_1RB0RF_1LE---_0RC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G B [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14580_07 : ~halts (TM_from_str "1RB0RB_1LC1RG_1RE0LD_1LC1RD_1RB1RF_1RG---_0RC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G B [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14580_08 : ~halts (TM_from_str "1RB0RB_1LC1RG_1RE0LD_1LC1RD_1RD0RF_1LA---_0RC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G B [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14580_09 : ~halts (TM_from_str "1RB0RB_1LC1RG_1RE0LD_1LC1RD_1RD1RF_1RG---_0RC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G B [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14580_10 : ~halts (TM_from_str "1RB0RB_1LC1RG_1RE0LD_1LC1RE_1LC0RF_1LA---_0RC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G B [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14580_11 : ~halts (TM_from_str "1RB0RB_1LC1RG_1RE0LD_1LC1RE_1LC1RF_1RG---_0RC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G B [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=1010 d1=0010 d1a=- *)
Lemma sbc7_14580_12 : ~halts (TM_from_str "1RB0RB_1LC1RG_1RF1RD_1LF0LE_1LA1LD_1RA0LD_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1LG_1LF1LD_1RF0RE_1RA1RD_1LA0RD_1LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F E D [1] [0] [1] [0] [1;0;1;0] [0;0;1;0] [1;1;1;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_14580_13 : ~halts (TM_from_str "1RB0RB_1RC---_0LD0RD_0LF0RE_1LC0RF_1LG1RC_1RG1RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D C F [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14580_14 : ~halts (TM_from_str "1RB0RB_1RC---_0RD0LG_1LD1LE_0LA0LF_1LE1LG_0LB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC---_0LD0RG_1RD1RE_0RA0RF_1RE1RG_0RB0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C E G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.
