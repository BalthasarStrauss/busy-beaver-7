(* SBC7_16899.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16899) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16899_00 : ~halts (TM_from_str "1RB1RD_1RC0RG_1LA0RD_0RG1RE_0LF---_0RC0LD_1LE1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16899_01 : ~halts (TM_from_str "1RB1RD_1RC0RG_1LA0RE_0RC0LE_0RG1RF_0LD---_1LF1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_16899_02 : ~halts (TM_from_str "1RB1RD_1RC0RG_1LA0RG_1LE1LD_0LF0RG_0LC---_1RA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC0LG_1RA0LG_1RE1RD_0RF0LG_0RC---_1LA0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B E A [1] [1] [1;0] [1] [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_16899_03 : ~halts (TM_from_str "1RB1RD_1RC0RG_1LA1RE_0RC1LE_0RB0LF_0LD1LA_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C B [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_16899_04 : ~halts (TM_from_str "1RB1RD_1RC0RG_1LA1RE_1RA1LE_0RB0LF_0LD1LA_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C B [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_16899_05 : ~halts (TM_from_str "1RB1RD_1RC0RG_1LA1RE_1RA1LE_0RB0LF_0LD1RF_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C B [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_16899_06 : ~halts (TM_from_str "1RB1RD_1RC0RG_1LA1RE_1RA1LE_0RB0LF_0LD1RF_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C B [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_16899_07 : ~halts (TM_from_str "1RB1RD_1RC0RG_1LA1RF_0LE1LD_1LB0LC_0LB---_1RA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC0LG_1RA1LF_0RE1RD_1RB0RC_0RB---_1LA0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B E A [1] [0] [1;0] [0] [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16899_08 : ~halts (TM_from_str "1RB1RD_1RC0RG_1LD---_1RF0LE_1LD1LC_1LD0RA_0RF1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B F [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16899_09 : ~halts (TM_from_str "1RB1RD_1RC0RG_1LD---_1RF0LE_1LD1LE_0LG0RA_0RF1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16899_10 : ~halts (TM_from_str "1RB1RD_1RC0RG_1LD---_1RF0LE_1LD1LE_1LD0RA_0RF1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16899_11 : ~halts (TM_from_str "1RB1RD_1RC0RG_1LD---_1RF0LE_1LD1LE_1RA0RA_0RF0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16899_12 : ~halts (TM_from_str "1RB1RD_1RC0RG_1LD---_1RF0LE_1LD1LF_1LD0RA_0RF1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B F [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=- *)
Lemma sbc7_16899_13 : ~halts (TM_from_str "1RB1RD_1RC0RG_1LD---_1RF0LE_1LG1LC_1LD0RA_0RF0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F B [0] [0] [1;0] [0] [0;1;0;0] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=- *)
Lemma sbc7_16899_14 : ~halts (TM_from_str "1RB1RD_1RC0RG_1LD---_1RF0LE_1LG1LC_1LD0RA_0RF0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F B [0] [0] [1;0] [0] [0;1;0;0] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.
