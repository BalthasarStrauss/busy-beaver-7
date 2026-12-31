(* SBC7_15034.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15034) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15034_00 : ~halts (TM_from_str "1RB0RF_1LC0RE_0LD0LD_1LA0LD_1RA1RG_0RB0LA_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15034_01 : ~halts (TM_from_str "1RB0RF_1LC0RE_0LD0LD_1LA0LD_1RA1RG_0RB0LA_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15034_02 : ~halts (TM_from_str "1RB0RF_1LC0RE_0LD0LD_1LA0LD_1RA1RG_0RB0LF_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15034_03 : ~halts (TM_from_str "1RB0RF_1LC0RE_0LD0LD_1LA0LD_1RA1RG_0RB0LF_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_15034_04 : ~halts (TM_from_str "1RB0RF_1LC0RE_0LD0LD_1LA0LD_1RA1RG_0RB0LF_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F E [1] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15034_05 : ~halts (TM_from_str "1RB0RF_1LC0RE_0LD0LD_1LA0RG_1RA1RG_0RB0LA_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15034_06 : ~halts (TM_from_str "1RB0RF_1LC0RE_0LD0LD_1LA1RG_1RA0RG_0RB0LA_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15034_07 : ~halts (TM_from_str "1RB0RF_1LC0RE_0LD0LD_1LA1RG_1RA0RG_0RB0LF_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_15034_08 : ~halts (TM_from_str "1RB0RF_1LC0RE_0LD0LD_1LA1RG_1RA0RG_0RB1LC_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F E [1] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15034_09 : ~halts (TM_from_str "1RB0RF_1LC0RE_0LD0LD_1LA1RG_1RA1RG_0RB0LF_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=00001 d1=00101 d1a=001 *)
Lemma sbc7_15034_10 : ~halts (TM_from_str "1RB0RF_1LC0RE_0LD1LB_1RA0RE_0LA0LE_0RD0RG_---1RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B A D [1] [1] [1;1] [1] [0;0;0;0;1] [0;0;1;0;1] [1;1;1;1;1] [0;0;1] [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15034_11 : ~halts (TM_from_str "1RB0RF_1LC0RE_0RA0LD_1LA---_0LC1LF_0LG1LF_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LE_0LA0RD_1RA---_0RC1RF_0RG1RF_0RC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15034_12 : ~halts (TM_from_str "1RB0RF_1LC0RE_0RA0LD_1LA---_1RB1LF_0LG1LF_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LE_0LA0RD_1RA---_1LB1RF_0RG1RF_0RC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15034_13 : ~halts (TM_from_str "1RB0RF_1LC0RE_0RA0LD_1LA---_1RB1LF_0LG1LF_0LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LE_0LA0RD_1RA---_1LB1RF_0RG1RF_0RC0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_15034_14 : ~halts (TM_from_str "1RB0RF_1LC0RE_0RA0LD_1LE0LG_1RA0LD_0LE---_1LE1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A B [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.
