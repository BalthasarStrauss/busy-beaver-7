(* SBC7_12927.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12927) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12927_00 : ~halts (TM_from_str "1RB0LA_1LC0RF_1RE0LD_1LE0RF_1LF0LG_1RB0RA_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LF_1LE0RD_1RE0LF_1RF0RG_1LB0LA_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_12927_01 : ~halts (TM_from_str "1RB0LA_1LC0RG_0RG0LD_0LE---_1LF0LC_1RB0LE_0RA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LG_0LG0RD_0RE---_1RF0RC_1LB0RE_0LA1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A E F [0] [0] [0;1;0] [0] [0;0;0;0;1;0] [0;1;0;0;1;0] [0;1;0;0;1;0] [0;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12927_02 : ~halts (TM_from_str "1RB0LA_1LC0RG_1RA0LD_1RE0RB_0RF0LB_1RC1RD_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12927_03 : ~halts (TM_from_str "1RB0LA_1LC0RG_1RA0LD_1RE0RB_0RF1LB_1RC1RD_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_12927_04 : ~halts (TM_from_str "1RB0LA_1LC1LA_1RE1LD_1RE0LG_1LB0RF_---0RC_1RA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC1RA_1LE1RD_1LE0RG_1RB0LF_---0LC_1LA1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A G [0] [0] [0;1] [0] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12927_05 : ~halts (TM_from_str "1RB0LA_1LC1LC_0RG0LD_1RE0LA_0RF---_1LA1RC_0LD0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12927_06 : ~halts (TM_from_str "1RB0LA_1LC1LF_---0LD_1RE0LA_1RB0LF_---0RG_0RE1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D E [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12927_07 : ~halts (TM_from_str "1RB0LA_1LC1LF_1RA0LD_0RE1RF_0LC0RA_0LA0RG_---1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12927_08 : ~halts (TM_from_str "1RB0LA_1LC1LG_1RD0LB_0LA0RE_1RF0LC_0RD0RF_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B F D [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12927_09 : ~halts (TM_from_str "1RB0LA_1LC1RD_0RA0LD_1RE1RF_0RB1LG_0LA---_0RG0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12927_10 : ~halts (TM_from_str "1RB0LA_1LC1RE_1LA1RD_0LG0RB_---0RF_1RG0RD_0LA1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B F [0] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12927_11 : ~halts (TM_from_str "1RB0LA_1LC1RF_0LE0RD_0RB1LC_1RD0LA_0RC0RG_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_12927_12 : ~halts (TM_from_str "1RB0LA_1RC---_1LD0RE_0RB0LE_0RG0LF_1RD0LA_1LF0RB") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat F E B [0] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_12927_13 : ~halts (TM_from_str "1RB0LA_1RC---_1RD0LF_0LE0RG_0RG0RF_1LD1LC_0RA0RG") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D G C [1] [0] [0;1] [0] [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_12927_14 : ~halts (TM_from_str "1RB0LA_1RC---_1RD0LG_1LE1LB_1LF1LE_0RA0RC_0LD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1LC---_1LD0RG_1RE1RB_1RF1RE_0LA0LC_0RD0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E F [1] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1;1] 15000%N. Qed.
