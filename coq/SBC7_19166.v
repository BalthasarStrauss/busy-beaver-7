(* SBC7_19166.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19166) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_19166_00 : ~halts (TM_from_str "1RB0RF_1RC0RG_0LD1RA_0LE1LE_1RB0LA_1LD---_0RC1RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E B C [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19166_01 : ~halts (TM_from_str "1RB0RF_1RC0RG_0RD0RF_0LE0LF_1LC0LG_1LA1LD_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A G F [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19166_02 : ~halts (TM_from_str "1RB0RF_1RC0RG_1LD0RA_1RF0LE_1LD1RF_0LD0RA_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_19166_03 : ~halts (TM_from_str "1RB0RF_1RC0RG_1LD0RE_1RE1LD_1RA0LF_0RC1LB_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B F E [1] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19166_04 : ~halts (TM_from_str "1RB0RF_1RC0RG_1LD1LB_1RA0LE_1LB0LF_0RA---_1RE0LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D F G [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19166_05 : ~halts (TM_from_str "1RB0RF_1RC0RG_1LD1RD_0RE0LC_0RB0LF_1LA0LB_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A G D [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19166_06 : ~halts (TM_from_str "1RB0RF_1RC0RG_1RD0LG_0LE---_1RA1LE_0LG1LD_0RA0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19166_07 : ~halts (TM_from_str "1RB0RF_1RC0RG_1RD0LG_0LE---_1RA1LE_1RB1LD_0RA0LC") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat E F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19166_08 : ~halts (TM_from_str "1RB0RF_1RC0RG_1RD1LC_0LE0RF_---1LC_0LG1LD_0RA0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19166_09 : ~halts (TM_from_str "1RB0RF_1RC0RG_1RD1LC_0LE0RF_---1LC_1RB1LD_0RA0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19166_10 : ~halts (TM_from_str "1RB0RF_1RC0RG_1RD1LE_0LC---_1RA1LE_0LG1LD_0RA0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19166_11 : ~halts (TM_from_str "1RB0RF_1RC0RG_1RD1LE_0LE---_1RA1LE_0LG1LD_0RA0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19166_12 : ~halts (TM_from_str "1RB0RF_1RC0RG_1RD1LE_0LE---_1RA1LE_1RB1LD_0RA0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19166_13 : ~halts (TM_from_str "1RB0RF_1RC0RG_1RD1RD_0LE---_1RA1LE_0LG1LD_0RA0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19166_14 : ~halts (TM_from_str "1RB0RF_1RC0RG_1RD1RD_0LE---_1RA1LE_1RB1LD_0RA0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
