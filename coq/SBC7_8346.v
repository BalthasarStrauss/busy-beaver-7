(* SBC7_8346.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 8346) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=25000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8346_00 : ~halts (TM_from_str "1RB---_1LC1LD_1LD0RC_0LE1LF_0RF1LG_1RC0LD_0LF1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RD_1RD0LC_0RE1RF_0LF1RG_1LC0RD_0RF1RA")). check_mirror_id7_bec. solve_sbc7b_vm 25000%N 5%nat C E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 20000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=00 qR=11 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_8346_01 : ~halts (TM_from_str "1RB---_1LC1LF_1LC0LD_1RE0LE_1RB0LF_1RC0RG_0RA1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E E B [0;0] [1;1] [1;0] [1;1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=01 qR=00 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_8346_02 : ~halts (TM_from_str "1RB---_1RC0RB_0LD1RG_1LF0RE_0RC1RD_1RE0LF_0RD1RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F E G [0;1] [0;0] [0;1] [0;0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001111 d1=111111 d1a=11111 *)
Lemma sbc7_8346_03 : ~halts (TM_from_str "1RB---_1RC1RD_0LB1RA_1LE1RB_0LF0RF_0LG0RD_1LB1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B D [0] [1] [0;1] [1] [0;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1;1;1;1] [1;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=25000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_8346_04 : ~halts (TM_from_str "1RB0LA_0LC1RG_1RE0LD_1LC1RD_---1RF_1RG0RB_0RA0RF") c0.
Proof. solve_sbc7b_vm 25000%N 2%nat D G B [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 20000%N. Qed.

(* SBC7B mir=False T0=25000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_8346_05 : ~halts (TM_from_str "1RB0LA_1LC0LF_1RD0LD_0RE0RG_0LF0RA_1RA0RC_1LF---") c0.
Proof. solve_sbc7b_vm 25000%N 3%nat A A D [0] [0] [0;1] [0] [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;0;0] 20000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=00 qR=11 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8346_06 : ~halts (TM_from_str "1RB0LA_1RC---_1RD0RE_0LE1LF_1RF1LA_1RA0LG_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D F [0;0] [1;1] [1;0] [1;1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=011001 d1=011011 d1a=01101 *)
Lemma sbc7_8346_07 : ~halts (TM_from_str "1RB0LB_0LC0RF_1LF1LD_0LE---_1LA1LA_0RG1LD_1LB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0LF_1RF1RD_0RE---_1RA1RA_0LG1RD_1RB0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F E C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;0;0;1] [0;1;1;0;1;1] [0;1;0;0;1;0] [0;1;1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=25000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8346_08 : ~halts (TM_from_str "1RB0LB_0RC0LB_1LD1RE_0LA0RG_0RF1RG_0LA0RB_0LD---") c0.
Proof. solve_sbc7_vm 25000%N 3%nat A B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 20000%N. Qed.

(* SBC7B mir=True T0=25000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_8346_09 : ~halts (TM_from_str "1RB0LB_0RC0LG_1LD1LE_0LE1RA_0RF1LC_0LA0RF_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0LC0RG_1RD1RE_0RE1LA_0LF1RC_0RA0LF_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 25000%N 3%nat F G C [0] [0] [0;1] [0] [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;0;0] 20000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=00 qR=11 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_8346_10 : ~halts (TM_from_str "1RB0LB_0RC0LG_1LD1RE_0LA---_1RF1RG_0RC0RF_0RC0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B F C [0;0] [1;1] [1;0] [1;1] [0;0;1;1] [0;1;1;1] [1;0;1;0] [0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=25000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8346_11 : ~halts (TM_from_str "1RB0LB_0RC1RD_1LD1RE_0LA1LF_0RD1RD_0RG---_0RC0RG") c0.
Proof. solve_sbc7b_vm 25000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 20000%N. Qed.

(* SBC7B mir=False T0=25000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8346_12 : ~halts (TM_from_str "1RB0LB_0RC1RE_1LD1RA_0LA1LG_0LE0RF_0LC0RB_---1RE") c0.
Proof. solve_sbc7b_vm 25000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 20000%N. Qed.

(* SBC7 mir=False T0=25000 bsz=4 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_8346_13 : ~halts (TM_from_str "1RB0LB_1LC0RD_1LA1LD_0RA0RE_1RD0LF_0RG---_0RF0RD") c0.
Proof. solve_sbc7_vm 25000%N 4%nat C D E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 20000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=10 qR=00 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_8346_14 : ~halts (TM_from_str "1RB0LB_1LC0RE_1RE1LD_0RA1RG_0RG0RF_0LG---_1LD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G B [1;0] [0;0] [1;0] [0;0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0;0;0] 15000%N. Qed.
