(* SBC7_13783.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13783) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_13783_00 : ~halts (TM_from_str "1RB0LD_1RC1LE_0LC0RD_0RE1LF_1LF1RA_0LG0RC_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G E C [0] [0] [1;0;0] [0] [0;0;0;0;1;0] [0;1;0;0;1;0] [1;0;0;1;0;0] [0;1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_13783_01 : ~halts (TM_from_str "1RB0LD_1RC1LE_0LD---_1RE1LA_1LF1RG_1RE0RB_1RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F G E [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_13783_02 : ~halts (TM_from_str "1RB0LD_1RC1LE_0RD0RF_1LA0RB_1RA0LA_1RG---_0RE0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B F [1] [1] [0;1] [1] [1;0;1;1] [1;0;1;0] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_13783_03 : ~halts (TM_from_str "1RB0LD_1RC1LE_0RD0RF_1LA0RB_1RA0LA_1RG---_0RE1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B F [1] [1] [0;1] [1] [1;0;1;1] [1;0;1;0] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13783_04 : ~halts (TM_from_str "1RB0LD_1RC1LE_0RD1RF_1LE1RG_0LB0RC_0LA---_0RE1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13783_05 : ~halts (TM_from_str "1RB0LD_1RC1LE_1LA0LE_1RB0LB_0RD0RF_1RA0RG_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C B [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_13783_06 : ~halts (TM_from_str "1RB0LD_1RC1LE_1LA0RA_1LA0LE_1LA1RF_0RB1RG_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B C [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_13783_07 : ~halts (TM_from_str "1RB0LD_1RC1LE_1LA0RA_1LA0LE_1LA1RF_0RG1RG_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B C [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13783_08 : ~halts (TM_from_str "1RB0LD_1RC1LE_1LA0RA_1LG0LC_---0RF_0LC0RB_1RF1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13783_09 : ~halts (TM_from_str "1RB0LD_1RC1LE_1LA0RA_1LG0LC_---0RF_1LC0RB_1RF0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B A [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13783_10 : ~halts (TM_from_str "1RB0LD_1RC1LE_1LA0RA_1LG0LC_---0RF_1RC0RB_1RE0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=8 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13783_11 : ~halts (TM_from_str "1RB0LD_1RC1LE_1LA0RB_1LE1LB_0LC1RF_0LA1LG_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1RE_1RA0LB_1RE1RB_0RC1LF_0RA1RG_---0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 8%nat B E A [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13783_12 : ~halts (TM_from_str "1RB0LD_1RC1LE_1LA0RB_1LF1RA_0LC1LB_1RC0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1RE_1RA0LB_1RF1LA_0RC1RB_1LC0RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat C D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13783_13 : ~halts (TM_from_str "1RB0LD_1RC1LE_1LA0RE_1LA0LD_1RF1RC_1RA0RG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13783_14 : ~halts (TM_from_str "1RB0LD_1RC1LE_1LA0RF_0LE0LD_0RC1RC_1RG---_1RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E F E [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
