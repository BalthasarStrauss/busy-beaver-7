(* SBC7_13786.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13786) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_13786_00 : ~halts (TM_from_str "1RB0LD_1RC1LF_1RD1RG_1LE0RB_0LF0LA_1RF0RD_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D B [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_13786_01 : ~halts (TM_from_str "1RB0LD_1RC1LG_0LA0RG_1LB0RE_0LF0LE_0RB---_1LD1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1RG_0RA0LG_1RB0LE_0RF0RE_0LB---_1RD1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D B [1] [1] [1;0] [1] [1;1;0;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_13786_02 : ~halts (TM_from_str "1RB0LD_1RC1LG_0LD0RA_1LE1RD_1RF0LA_0RB1RF_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A B [0] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13786_03 : ~halts (TM_from_str "1RB0LD_1RC1LG_0LD0RF_1LB0RE_0RC0LE_1RD---_0RA1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G D C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13786_04 : ~halts (TM_from_str "1RB0LD_1RC1LG_0LD0RF_1LB0RE_0RC1LG_1RD---_0RA1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G D C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_13786_05 : ~halts (TM_from_str "1RB0LD_1RC1LG_0RD0RF_1LE0RB_0LA0LD_1RG---_0RE0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E E F [1] [0] [0;0] [0] [1;0;1;1] [1;0;1;0] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_13786_06 : ~halts (TM_from_str "1RB0LD_1RC1LG_1LA1RE_1RA1LE_0RF0LD_1RC0RB_---0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F C [0] [0] [1;0] [0] [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13786_07 : ~halts (TM_from_str "1RB0LD_1RC1LG_1LD1RF_0LF0LE_0RA1LC_0LE0LG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1RG_1RD1LF_0RF0RE_0LA1RC_0RE0RG_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=00111 d1=10111 d1a=1 *)
Lemma sbc7_13786_08 : ~halts (TM_from_str "1RB0LD_1RC1LG_1LD1RF_1LG1LE_---1LB_0LF0RG_1RB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1RG_1RD1LF_1RG1RE_---1RB_0RF0LG_1LB0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [1] [1] [1] [1] [0;0;1;1;1] [1;0;1;1;1] [1;1;1;1;1] [1] [0;0;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_13786_09 : ~halts (TM_from_str "1RB0LD_1RC1LG_1RD---_0LA0RE_1LF0RF_0LD1RG_0RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D E G [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_13786_10 : ~halts (TM_from_str "1RB0LD_1RC1LG_1RD0RC_1LE1RF_1RC1LA_0RA0RB_---1RE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E C B [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_13786_11 : ~halts (TM_from_str "1RB0LD_1RC1LG_1RD0RE_1LE1RF_0LF1LA_0RC0RB_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E E F [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=011110 d1=011000 d1a=- *)
Lemma sbc7_13786_12 : ~halts (TM_from_str "1RB0LD_1RC1RA_1LA0LE_0RG1LC_1LF1RF_0RG---_0RA0LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F A B [1] [0] [0;1;0] [0] [0;1;1;1;1;0] [0;1;1;0;0;0] [0;1;0;0;1;0] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_13786_13 : ~halts (TM_from_str "1RB0LD_1RC1RA_1LA0RD_0RF0LE_1LA0LF_0LG1RB_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B D [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_13786_14 : ~halts (TM_from_str "1RB0LD_1RC1RA_1LA0RD_1RF0LE_1LA1LG_1RC0LG_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B D [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.
