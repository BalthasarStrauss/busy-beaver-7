(* SBC7_16476.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16476) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=111110 d1=111111 d1a=- *)
Lemma sbc7_16476_00 : ~halts (TM_from_str "1RB1LF_1RC1RE_1RD0RB_1LC1RA_1LD---_0LB0LG_0LB0LA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F B A [1] [0] [0;0;1] [0] [1;1;1;1;1;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_16476_01 : ~halts (TM_from_str "1RB1LF_1RC1RE_1RD0RG_1LB1RF_0LA1LF_0RC0LE_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D C [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_16476_02 : ~halts (TM_from_str "1RB1LF_1RC1RE_1RD0RG_1LB1RF_0LA1LF_0RC0LE_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D C [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_16476_03 : ~halts (TM_from_str "1RB1LF_1RC1RE_1RD1RE_1LE---_1RF0LA_1LE0LG_0LC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B E [0] [1] [0;1] [1] [0;1;1;1] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16476_04 : ~halts (TM_from_str "1RB1LF_1RC1RF_0RD0LC_1LE1RG_0LB0RC_0LC0RE_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C G C [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16476_05 : ~halts (TM_from_str "1RB1LF_1RC1RF_0RD0LD_1LE1RG_0LB0RC_1LE0RE_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16476_06 : ~halts (TM_from_str "1RB1LF_1RC1RF_0RD0LF_1LE1RG_0LB0RC_1LE0RE_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=100110 d1a=1 *)
Lemma sbc7_16476_07 : ~halts (TM_from_str "1RB1LF_1RC1RG_0LD0LC_1LA0RE_0LD1RC_1LE0RD_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC1LG_0RD0RC_1RA0LE_0RD1LC_1RE0LD_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F D E [0] [0] [1;1;0] [0] [0;0;0;1;1;0] [1;0;0;1;1;0] [1;1;0;1;1;0] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16476_08 : ~halts (TM_from_str "1RB1LF_1RC1RG_0LD0LE_1LE0RD_0LA0RA_0LB1LE_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC1LG_0RD0RE_1RE0LD_0RA0LA_0RB1RE_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_16476_09 : ~halts (TM_from_str "1RB1LF_1RC1RG_0RD0LC_0LE1RE_1LA0RB_1LC0LB_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC1LG_0LD0RC_0RE1LE_1RA0LB_1RC0RB_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C C F [1] [0] [0;1] [0] [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=011101 d1=111101 d1a=1 *)
Lemma sbc7_16476_10 : ~halts (TM_from_str "1RB1LF_1RC1RG_0RD1LA_1LE---_1RF0LE_0LC1LG_0RB0RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A G E [1] [1] [0;1;1] [1] [0;1;1;1;0;1] [1;1;1;1;0;1] [0;1;1;0;1;1] [1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_16476_11 : ~halts (TM_from_str "1RB1LF_1RC1RG_1LD0RA_0LF0LE_---0LC_1RF0RC_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C A [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_16476_12 : ~halts (TM_from_str "1RB1LF_1RC1RG_1LD0RA_0LF0LE_1LD0LE_1RF0RC_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C A [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=01100 d1=11100 d1a=1 *)
Lemma sbc7_16476_13 : ~halts (TM_from_str "1RB1LF_1RC1RG_1LD0RE_0LF0LE_0RA0LC_1RE1LD_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F A B [0] [0] [1;0;0] [0] [0;1;1;0;0] [1;1;1;0;0] [1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=00111 d1=10111 d1a=1 *)
Lemma sbc7_16476_14 : ~halts (TM_from_str "1RB1LF_1RC1RG_1LD0RE_1LA1RC_1LD0RB_0RF0LC_---1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G B [1] [1] [1] [1] [0;0;1;1;1] [1;0;1;1;1] [1;1;1;1;1] [1] [0;0;1;1;1] 15000%N. Qed.
