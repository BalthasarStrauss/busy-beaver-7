(* SBC7_19063.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19063) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19063_00 : ~halts (TM_from_str "1RB0RE_1RC0RG_0LD1RA_1RF1LC_0RF---_0RG1LD_0LC1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19063_01 : ~halts (TM_from_str "1RB0RE_1RC0RG_1LD0LE_1RF0LC_0LB0RC_0RC0RA_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat D A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0110 d1a=- *)
Lemma sbc7_19063_02 : ~halts (TM_from_str "1RB0RE_1RC0RG_1LD0RA_0LF0LE_0LA0LC_1LG---_0RC1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C B [0] [0] [1;0] [0] [0;1;0;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_19063_03 : ~halts (TM_from_str "1RB0RE_1RC0RG_1LD0RA_1LE0LD_0LA0LF_0LC0LE_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC0LG_1RD0LA_1RE0RD_0RA0RF_0RC0RE_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C D F [1] [0] [1;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_19063_04 : ~halts (TM_from_str "1RB0RE_1RC0RG_1LD0RA_1LE0LD_0LA0LF_0LC0LE_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC0LG_1RD0LA_1RE0RD_0RA0RF_0RC0RE_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C D F [1] [0] [1;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_19063_05 : ~halts (TM_from_str "1RB0RE_1RC0RG_1LD0RA_1LE0LD_0LA0LF_1LC0LE_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC0LG_1RD0LA_1RE0RD_0RA0RF_1RC0RE_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C D F [1] [0] [1;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=000101 d1=001101 d1a=001 *)
Lemma sbc7_19063_06 : ~halts (TM_from_str "1RB0RE_1RC0RG_1LD0RA_1LE0LE_0LF0LD_1LA0RB_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC0LG_1RD0LA_1RE0RE_0RF0RD_1RA0LB_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat G E F [0] [1] [1;0;1] [1] [0;0;0;1;0;1] [0;0;1;1;0;1] [1;0;1;1;1;0] [0;0;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19063_07 : ~halts (TM_from_str "1RB0RE_1RC0RG_1LD0RA_1RE0LD_0LF0RA_0LC1LD_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19063_08 : ~halts (TM_from_str "1RB0RE_1RC0RG_1LD0RA_1RE0LD_0LF0RA_0LD1LD_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19063_09 : ~halts (TM_from_str "1RB0RE_1RC0RG_1LD1LC_1RA0LC_1RB0RF_0LB---_0RA1RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_19063_10 : ~halts (TM_from_str "1RB0RE_1RC0RG_1LD1LD_1RA1LD_0RA1LF_0LG---_1LE0LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D E G [1] [0] [0;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19063_11 : ~halts (TM_from_str "1RB0RE_1RC0RG_1LD1RD_1RE0LC_0LB0LF_0RE1LA_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A G D [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=010110 d1=100110 d1a=11 *)
Lemma sbc7_19063_12 : ~halts (TM_from_str "1RB0RE_1RC0RG_1LD1RF_0LA1LE_1RC0LC_0RA0LF_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D F A [1] [1] [0;1;1] [1] [0;1;0;1;1;0] [1;0;0;1;1;0] [0;1;1;0;1;1] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=010110 d1=100110 d1a=11 *)
Lemma sbc7_19063_13 : ~halts (TM_from_str "1RB0RE_1RC0RG_1LD1RF_0LA1LE_1RG0LC_0RA0LF_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D F A [1] [1] [0;1;1] [1] [0;1;0;1;1;0] [1;0;0;1;1;0] [0;1;1;0;1;1] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_19063_14 : ~halts (TM_from_str "1RB0RE_1RC0RG_1RD---_0RE1LB_1LF0LE_1LA1LG_1RD1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G A [1] [0] [0;1] [0] [1;1;0;0] [1;1;0;1] [0;1;0;1] [1;1;0;1] [1;0;0] 15000%N. Qed.
