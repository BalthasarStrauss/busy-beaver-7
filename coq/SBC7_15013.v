(* SBC7_15013.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15013) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_15013_00 : ~halts (TM_from_str "1RB0RF_1LB1LC_1RD0LD_0LA0RE_1RD1RA_1LD1RG_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RB1RC_1LD0RD_0RA0LE_1LD1LA_1RD1LG_---0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A A D [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_15013_01 : ~halts (TM_from_str "1RB0RF_1LB1LC_1RD0LD_0LA0RE_1RG1RA_1LD1RD_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RB1RC_1LD0RD_0RA0LE_1LG1LA_1RD1LD_---0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A A D [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=1101 d1=0101 d1a=01 *)
Lemma sbc7_15013_02 : ~halts (TM_from_str "1RB0RF_1LB1RC_0RD0RB_1LE1RA_0LA0RG_0LD---_0LC0LG") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E C A [1] [1] [0;1] [1] [1;1;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=1101 d1=0101 d1a=01 *)
Lemma sbc7_15013_03 : ~halts (TM_from_str "1RB0RF_1LB1RC_0RD0RB_1LE1RA_0LA1RF_0LD0LG_---0LC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E C A [1] [1] [0;1] [1] [1;1;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=011100 d1=011101 d1a=- *)
Lemma sbc7_15013_04 : ~halts (TM_from_str "1RB0RF_1LB1RC_1RF1LD_0LF0LE_0LC1LG_0RA0LF_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D F C [1] [0] [0;0;1] [0] [0;1;1;1;0;0] [0;1;1;1;0;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=010011 d1=010010 d1a=- *)
Lemma sbc7_15013_05 : ~halts (TM_from_str "1RB0RF_1LC---_0LD0LD_0LE0RB_1LF0RF_0RG0LB_1RA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC---_0RD0RD_0RE0LB_1RF0LF_0LG0RB_1LA1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat G C E [0] [1] [0;1;0] [1] [0;1;0;0;1;1] [0;1;0;0;1;0] [0;1;0;0;1;0] (@nil Sym) [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=010011 d1=010010 d1a=- *)
Lemma sbc7_15013_06 : ~halts (TM_from_str "1RB0RF_1LC---_0LD0LD_0LE0RB_1LF1LG_0RG0LB_1RA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC---_0RD0RD_0RE0LB_1RF1RG_0LG0RB_1LA1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat G C E [0] [1] [0;1;0] [1] [0;1;0;0;1;1] [0;1;0;0;1;0] [0;1;0;0;1;0] (@nil Sym) [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=010011 d1=010010 d1a=- *)
Lemma sbc7_15013_07 : ~halts (TM_from_str "1RB0RF_1LC---_0LD0LD_0LE0RB_1LF1LG_0RG0LB_1RA1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC---_0RD0RD_0RE0LB_1RF1RG_0LG0RB_1LA1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat G C E [0] [1] [0;1;0] [1] [0;1;0;0;1;1] [0;1;0;0;1;0] [0;1;0;0;1;0] (@nil Sym) [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=010011 d1=010010 d1a=- *)
Lemma sbc7_15013_08 : ~halts (TM_from_str "1RB0RF_1LC---_0LD0LD_0LE1RB_1LF1LG_0RG0LB_1RA1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC---_0RD0RD_0RE1LB_1RF1RG_0LG0RB_1LA1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat G C E [0] [1] [0;1;0] [1] [0;1;0;0;1;1] [0;1;0;0;1;0] [0;1;0;0;1;0] (@nil Sym) [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15013_09 : ~halts (TM_from_str "1RB0RF_1LC---_0LD0RC_1RE1LG_1RF0LC_1LA1LC_0LE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC---_0RD0LC_1LE1RG_1LF0RC_1RA1RC_0RE0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D E [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=011111 d1=011011 d1a=- *)
Lemma sbc7_15013_10 : ~halts (TM_from_str "1RB0RF_1LC---_0LE1LD_1LC0LC_1LF0LA_1RG1RG_0RA1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC---_0RE1RD_1RC0RC_1RF0RA_1LG1LG_0LA1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G A D [1] [0] [0;0;1] [0] [0;1;1;1;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=011111 d1=010011 d1a=- *)
Lemma sbc7_15013_11 : ~halts (TM_from_str "1RB0RF_1LC---_0LE1LD_1LC0LD_1LF0LA_1RG1RG_0RA1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC---_0RE1RD_1RC0RD_1RF0RA_1LG1LG_0LA1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G A D [1] [0] [0;0;1] [0] [0;1;1;1;1;1] [0;1;0;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_15013_12 : ~halts (TM_from_str "1RB0RF_1LC---_0LG1LD_1LE0RE_1RA0LC_1RE0RD_1LE0RG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C A F [0] [1] [1;1;0] [1] [0;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=100111 d1=111111 d1a=- *)
Lemma sbc7_15013_13 : ~halts (TM_from_str "1RB0RF_1LC---_0RE1LD_1LE1LB_1RA0LG_0RE0LC_0LD0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC---_0LE1RD_1RE1RB_1LA0RG_0LE0RC_0RD0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C D [0] [1] [1;0] [1] [1;0;0;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] (@nil Sym) [0;0;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=100111 d1=111111 d1a=- *)
Lemma sbc7_15013_14 : ~halts (TM_from_str "1RB0RF_1LC---_0RE1LD_1LE1LB_1RA0LG_0RE0LF_0LD0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC---_0LE1RD_1RE1RB_1LA0RG_0LE0RF_0RD0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C D [0] [1] [1;0] [1] [1;0;0;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] (@nil Sym) [0;0;1;1;1] 15000%N. Qed.
