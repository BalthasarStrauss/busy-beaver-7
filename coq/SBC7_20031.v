(* SBC7_20031.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20031) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_20031_00 : ~halts (TM_from_str "1RB1RA_1RC1RB_1LD1RG_0LA0LE_0LE0RF_0LC---_0RB0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [1] [1] [0;1] [1] [0;1;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=011111 d1=111111 d1a=111 *)
Lemma sbc7_20031_01 : ~halts (TM_from_str "1RB1RA_1RC1RE_1RD0RB_1LC1LA_1LF0LG_---0LE_0LD1LF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G C B [0] [1] [0;1;0] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1;1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1101 d1=1111 d1a=11 *)
Lemma sbc7_20031_02 : ~halts (TM_from_str "1RB1RA_1RC1RF_0RD0RE_1LE1RF_0LF---_1RC0LG_1LA0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E F [0] [0] [0;1] [0] [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_20031_03 : ~halts (TM_from_str "1RB1RA_1RC1RF_1LD0RA_0LB0LE_1RA0LC_1LD0RG_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A G [1] [1] [0] [1] [0;1;1;1] [0;1;1;0] [0;0;1;1] (@nil Sym) [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_20031_04 : ~halts (TM_from_str "1RB1RA_1RC1RF_1LD0RA_0LB0LE_1RA0LC_1LD1RG_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A G [1] [1] [0] [1] [0;1;1;1] [0;1;1;0] [0;0;1;1] (@nil Sym) [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=1 d0=111101 d1=111111 d1a=11 *)
Lemma sbc7_20031_05 : ~halts (TM_from_str "1RB1RA_1RC1RF_1LD1RG_0RC1LE_0LF1LF_1RA0LC_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat E F A [1] [1] [1;0;1] [1] [1;1;1;1;0;1] [1;1;1;1;1;1] [1;0;1;1;0;1] [1;1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=1 *)
Lemma sbc7_20031_06 : ~halts (TM_from_str "1RB1RA_1RC1RG_1LD1RD_0RB0LE_1LC1LF_0LA0LE_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=1 *)
Lemma sbc7_20031_07 : ~halts (TM_from_str "1RB1RA_1RC1RG_1LD1RF_0LA0LE_1LC1LD_0RB0LE_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_20031_08 : ~halts (TM_from_str "1RB1RA_1RC1RG_1RD1LF_1LE0RE_0RA0LC_0LD1RE_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat D A B [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_20031_09 : ~halts (TM_from_str "1RB1RA_1RC1RG_1RD1RC_1LE0RB_1RE0LF_0LA1LE_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C D [0] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20031_10 : ~halts (TM_from_str "1RB1RB_0LB0LC_0LD0LG_1RE1LF_0RF0LA_1LC0RC_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0RB0RC_0RD0RG_1LE1RF_0LF0RA_1RC0LC_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20031_11 : ~halts (TM_from_str "1RB1RB_0LB0RC_0RD0RG_1LE1RF_0LF0RA_1RC0LC_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20031_12 : ~halts (TM_from_str "1RB1RB_0LB1LC_1LD0LG_1RE0RB_0RG1RF_0RD0RE_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_20031_13 : ~halts (TM_from_str "1RB1RB_0LB1LC_1LD0LG_1RE0RB_1RB1RF_0RD0RE_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E F [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20031_14 : ~halts (TM_from_str "1RB1RB_0LB1LC_1LD0LG_1RE0RB_1RG1RF_0RD0RE_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.
