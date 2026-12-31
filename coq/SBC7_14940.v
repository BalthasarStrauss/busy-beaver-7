(* SBC7_14940.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14940) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14940_00 : ~halts (TM_from_str "1RB0RE_1LC1RG_0LF1LD_0RA---_0RB1RC_1RE0LE_0RC0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=- *)
Lemma sbc7_14940_01 : ~halts (TM_from_str "1RB0RE_1LC1RG_0LG0LD_1RE1RA_0LE1RF_0RB---_1RE0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F G [0] [1] [0;1] [1] [1;1;0;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_14940_02 : ~halts (TM_from_str "1RB0RE_1LC1RG_0RC1LD_1RA0LF_1LF1RA_0LA0LC_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LG_0LC1RD_1LA0RF_1RF1LA_0RA0RC_---1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A A F [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_14940_03 : ~halts (TM_from_str "1RB0RE_1LC1RG_1LE0LD_0LC---_0RF0LA_1RB1LF_0LA1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LG_1RE0RD_0RC---_0LF0RA_1LB1RF_0RA1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D A [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_14940_04 : ~halts (TM_from_str "1RB0RE_1LC1RG_1LE1LD_0RA---_1RF0LB_1LF1LB_0LA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LG_1RE1RD_0LA---_1LF0RB_1RF1RB_0RA0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E C [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_14940_05 : ~halts (TM_from_str "1RB0RE_1LC1RG_1LE1LD_0RE0RA_1RB0LF_1LB---_0RA1RG") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C A B [1] [0] [1;0] [0] [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14940_06 : ~halts (TM_from_str "1RB0RE_1LC1RG_1LG1RD_1RE0LE_0RC1LF_0RB0RA_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D E [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_14940_07 : ~halts (TM_from_str "1RB0RE_1LC1RG_1RA0LD_0RB1LC_0LC1LF_0LC---_0RA1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_14940_08 : ~halts (TM_from_str "1RB0RE_1LC1RG_1RA0LD_0RB1LC_0LC1LF_0LG---_0RA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14940_09 : ~halts (TM_from_str "1RB0RE_1LC1RG_1RA0LD_1LC1RB_1LF---_1RB0RB_0RC0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G B [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14940_10 : ~halts (TM_from_str "1RB0RE_1LC1RG_1RA0LD_1LC1RD_1LF---_1RB0RB_0RC0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G B [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_14940_11 : ~halts (TM_from_str "1RB0RE_1LC1RG_1RA0LD_1LC1RE_1LF---_0RG1LF_0RA0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A B [0] [0] [1;0] [0] [1;1;0;0] [1;1;0;1] [1;0;1;0] [1;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_14940_12 : ~halts (TM_from_str "1RB0RE_1LC1RG_1RA1RD_---1LE_0LG0LF_1LE1RB_0RA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E E G [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_14940_13 : ~halts (TM_from_str "1RB0RE_1LC1RG_1RB0LD_0RE1LE_1LF0LD_1LA---_1RC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A G B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_14940_14 : ~halts (TM_from_str "1RB0RE_1LC1RG_1RB0LD_1LE---_1LF1LF_1LA0LB_0RC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A G B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.
