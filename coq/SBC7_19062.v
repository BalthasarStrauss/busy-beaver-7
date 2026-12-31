(* SBC7_19062.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19062) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=010110 d1=100110 d1a=11 *)
Lemma sbc7_19062_00 : ~halts (TM_from_str "1RB0RE_1RC0RC_1LD1RF_0LA1LE_1RG0LC_0RA0LF_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D F A [1] [1] [0;1;1] [1] [0;1;0;1;1;0] [1;0;0;1;1;0] [0;1;1;0;1;1] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=010110 d1=100110 d1a=11 *)
Lemma sbc7_19062_01 : ~halts (TM_from_str "1RB0RE_1RC0RC_1LD1RG_0LA1LE_1RC0LF_1LD---_0RA0LG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D G A [1] [1] [0;1;1] [1] [0;1;0;1;1;0] [1;0;0;1;1;0] [0;1;1;0;1;1] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_19062_02 : ~halts (TM_from_str "1RB0RE_1RC0RC_1RD0LE_0LE0RG_0LG1LF_1RA1LB_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F E C [1] [0] [0;1;0;1] [0] [0;0;1;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=111110 d1a=11 *)
Lemma sbc7_19062_03 : ~halts (TM_from_str "1RB0RE_1RC0RD_0LD0LE_1LF1LE_0RA0LC_1RF1RG_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D A G [0] [0] [0;1;0] [0] [0;0;1;1;1;0] [1;1;1;1;1;0] [0;1;0;0;1;0] [1;1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=111110 d1a=11 *)
Lemma sbc7_19062_04 : ~halts (TM_from_str "1RB0RE_1RC0RD_0LD0LE_1LF1LE_0RA0LC_1RG---_0RA1RG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D A G [0] [0] [0;1;0] [0] [0;0;1;1;1;0] [1;1;1;1;1;0] [0;1;0;0;1;0] [1;1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19062_05 : ~halts (TM_from_str "1RB0RE_1RC0RE_1RD1LE_1LB1RA_0RD0LF_1LG---_0LB1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G A E [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19062_06 : ~halts (TM_from_str "1RB0RE_1RC0RF_1LD0LC_1RE1LC_0LA0RB_---1LG_1RG0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F E [1] [0] [1;1] [0] [0;0;0;1] [0;1;0;1] [1;1;1;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19062_07 : ~halts (TM_from_str "1RB0RE_1RC0RF_1LD0LC_1RE1LC_0LA0RB_1RG0LF_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F E [1] [0] [1;1] [0] [0;0;0;1] [0;1;0;1] [1;1;1;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_19062_08 : ~halts (TM_from_str "1RB0RE_1RC0RF_1LD0LC_1RE1LC_0LA0RB_1RG1LF_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A B [1] [0] [1;1] [0] [1;0;0;0] [1;0;1;0] [1;1;1;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19062_09 : ~halts (TM_from_str "1RB0RE_1RC0RF_1LD0RB_1LE0LD_0LA0LF_0LD1LG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC0LF_1RD0LB_1RE0RD_0RA0RF_0RD1RG_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E D [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19062_10 : ~halts (TM_from_str "1RB0RE_1RC0RF_1LD0RE_1LA0LE_0RF0LC_0LA1RG_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G E [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_19062_11 : ~halts (TM_from_str "1RB0RE_1RC0RF_1LD1LD_1RA1LD_0LF1LE_0RG0LC_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C A G [0] [0] [0;1;0] [0] [0;0;0;0;1;0] [0;1;0;0;1;0] [0;1;0;0;1;0] [0;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19062_12 : ~halts (TM_from_str "1RB0RE_1RC0RF_1RD1LC_0LC0RE_0LF1LD_0RA0RG_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19062_13 : ~halts (TM_from_str "1RB0RE_1RC0RF_1RD1LC_1RE0RE_0LF1LG_0RA0LC_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19062_14 : ~halts (TM_from_str "1RB0RE_1RC0RG_0LD0LE_0LF1LA_0RB1LD_1LA0LF_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
