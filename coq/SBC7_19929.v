(* SBC7_19929.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19929) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1011 d1a=1 *)
Lemma sbc7_19929_00 : ~halts (TM_from_str "1RB1LF_1RC0RG_0RD1RC_1LE0RG_0LA---_0RG1LB_1RC0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B C D [1] [1] [1;0] [1] [0;0;1;1] [1;0;1;1] [1;0;1;0] [1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19929_01 : ~halts (TM_from_str "1RB1LF_1RC0RG_1LD0LF_1LF1LE_0LC0LD_0RF1RB_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0LG_1RD0RF_1RF1RE_0RC0RD_0LF1LB_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_19929_02 : ~halts (TM_from_str "1RB1LF_1RC0RG_1LD0RA_0LF0LE_---0LC_1RF0RC_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C A [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_19929_03 : ~halts (TM_from_str "1RB1LF_1RC0RG_1LD0RA_0LF0LE_---0LC_1RF0RC_1LG1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C A [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_19929_04 : ~halts (TM_from_str "1RB1LF_1RC0RG_1LD0RA_0LF0LE_0LE0LC_1RF0RC_1LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C A [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1001 d1a=- *)
Lemma sbc7_19929_05 : ~halts (TM_from_str "1RB1LF_1RC0RG_1LD0RA_0LF0LE_0RC0LC_1RE1LE_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G A [1] [0] [0;1] [0] [1;0;0;0] [1;0;0;1] [0;1;0;1] (@nil Sym) [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_19929_06 : ~halts (TM_from_str "1RB1LF_1RC0RG_1LD0RA_0LF0LE_1LD0LE_1RF0RC_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C A [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_19929_07 : ~halts (TM_from_str "1RB1LF_1RC0RG_1LD0RA_0LF0LE_1RC0LC_1RF0RC_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C A [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19929_08 : ~halts (TM_from_str "1RB1LF_1RC0RG_1LD0RA_1RC0LE_1LD1LF_0RD---_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19929_09 : ~halts (TM_from_str "1RB1LF_1RC0RG_1LD0RA_1RC0LE_1LD1LF_0RF0LC_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19929_10 : ~halts (TM_from_str "1RB1LF_1RC0RG_1LD0RA_1RC0LE_1LD1LF_0RF0LE_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19929_11 : ~halts (TM_from_str "1RB1LF_1RC0RG_1LD0RA_1RE0LD_0LF0RA_0RD1LD_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19929_12 : ~halts (TM_from_str "1RB1LF_1RC0RG_1LD0RA_1RF0LE_1LD1LF_0RD0RA_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_19929_13 : ~halts (TM_from_str "1RB1LF_1RC0RG_1LD0RD_1RA0LE_1LD0LE_0RC0LA_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D D G [1] [0] [0;0;1] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001011 d1=011011 d1a=011 *)
Lemma sbc7_19929_14 : ~halts (TM_from_str "1RB1LF_1RC0RG_1LD0RD_1RA0LE_1LD0LE_0RC0LA_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A F [0] [1] [0;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] [0;1;1] [1;0;1;1] 15000%N. Qed.
