(* SBC7_20363.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20363) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_20363_00 : ~halts (TM_from_str "1RB1RG_0RC0LE_0LD0RF_0LE1LD_1RE1RC_---0RA_0RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F G [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_20363_01 : ~halts (TM_from_str "1RB1RG_0RC0LE_0LD0RF_0LE1LD_1RE1RC_---0RA_0RA1LE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F G [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_20363_02 : ~halts (TM_from_str "1RB1RG_0RC0LE_0RD0LF_1RE0RC_1LB0RF_0LA0RG_1LB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C F [0] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_20363_03 : ~halts (TM_from_str "1RB1RG_0RC0LE_1LD1RA_0LE0RB_1LF0RD_1RD1LD_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E C E [0] [0] [1;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20363_04 : ~halts (TM_from_str "1RB1RG_0RC0LE_1LD1RA_0RB0LF_1RC0RD_1RB0LB_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20363_05 : ~halts (TM_from_str "1RB1RG_0RC0LE_1LD1RA_0RB0LF_1RC0RD_1RB0LB_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20363_06 : ~halts (TM_from_str "1RB1RG_0RC0LE_1LD1RA_0RE---_0RC1LF_0LA1RG_0LB0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20363_07 : ~halts (TM_from_str "1RB1RG_0RC0LE_1LD1RA_0RE0RD_0RC1LF_0LA1RD_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20363_08 : ~halts (TM_from_str "1RB1RG_0RC0LE_1RD0RA_1LB0RG_1LF0RA_0LA0LF_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC0RE_1LD0LA_1RB0LG_1RF0LA_0RA0RF_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G F A [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_20363_09 : ~halts (TM_from_str "1RB1RG_0RC0LE_1RD0RG_1LB1RB_1LF1LB_1RA1RB_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D C [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20363_10 : ~halts (TM_from_str "1RB1RG_0RC0LE_1RD1LE_1LC0RA_0LF0RB_1RC0LA_1LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C A [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_20363_11 : ~halts (TM_from_str "1RB1RG_0RC0LE_1RD1LG_1LB0RA_0LF0RB_1LB0LF_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E C D [0] [0] [1;0;0] [0] [1;0;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_20363_12 : ~halts (TM_from_str "1RB1RG_0RC0LE_1RD1RA_1LB0RD_0LF1LB_1RG1RD_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D G [0] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_20363_13 : ~halts (TM_from_str "1RB1RG_0RC0LE_1RD1RA_1LB0RD_1LF1LB_1RD1RE_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D G [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_20363_14 : ~halts (TM_from_str "1RB1RG_0RC0LF_0LD0RB_1RE0LA_0RF1LC_1LC1RA_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C B A [1] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.
