(* SBC7_17202.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17202) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=010011 d1=010101 d1a=- *)
Lemma sbc7_17202_00 : ~halts (TM_from_str "1RB1RF_1LC1LF_0RA0LD_0LE0LG_1RC0LA_0RE0RA_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C F [0] [1] [0;0;1] [1] [0;1;0;0;1;1] [0;1;0;1;0;1] [0;0;1;0;0;1] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17202_01 : ~halts (TM_from_str "1RB1RF_1LC1LF_0RA0LD_1LE---_1RF0LG_1LG0RA_0LC0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RF_0LA0RD_1RE---_1LF0RG_1RG0LA_0RC0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_17202_02 : ~halts (TM_from_str "1RB1RF_1LC1LF_0RD1LC_0RB1LE_1LF---_1RA0LG_0LD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RF_0LD1RC_0LB1RE_1RF---_1LA0RG_0RD0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F F D [1] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=010011 d1=010101 d1a=- *)
Lemma sbc7_17202_03 : ~halts (TM_from_str "1RB1RF_1LC1LF_1LA0LD_0LE0LG_1RC0LA_0RE0RA_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C F [0] [1] [0;0;1] [1] [0;1;0;0;1;1] [0;1;0;1;0;1] [0;0;1;0;0;1] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_17202_04 : ~halts (TM_from_str "1RB1RF_1LC1LF_1LA1LD_1LE---_1RF1LG_0RG0RA_0LB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RF_1RA1RD_1RE---_1LF1RG_0LG0LA_0RB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F G F [1] [1] [0;1] [1] [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17202_05 : ~halts (TM_from_str "1RB1RF_1LC1LF_1LE0RD_---1RC_0LA1RE_1LB0RG_0LB1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RF_1RE0LD_---1LC_0RA1LE_1RB0LG_0RB1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E F B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=101 d1=111 d1a=11 *)
Lemma sbc7_17202_06 : ~halts (TM_from_str "1RB1RF_1LC1LF_1LE0RD_---1RC_0LA1RE_1LB1LG_0RE0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RF_1RE0LD_---1LC_0RA1LE_1RB1RG_0LE0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E G B [1] [1] [1;1] [1] [1;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_17202_07 : ~halts (TM_from_str "1RB1RF_1LC1LF_1LF1LD_0RE0LG_1LC0RF_1RA0LE_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RF_1RF1RD_0LE0RG_1RC0LF_1LA0RE_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F F C [1] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17202_08 : ~halts (TM_from_str "1RB1RF_1LC1LF_1RA0LD_0RE0LA_0LC0RA_0LD0RG_---1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_17202_09 : ~halts (TM_from_str "1RB1RF_1LC1LF_1RF1RD_---0LE_1LB0LE_0RA0RG_1LB0RC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B C F [1] [0] [0;0;1] [0] [0;0;1;0;1;0] [0;1;1;0;1;0] [0;0;1;0;0;1] [0;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17202_10 : ~halts (TM_from_str "1RB1RF_1LC1LF_1RG0RD_0RA0LE_1LA---_0RC0LG_1RD0LD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat G A C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17202_11 : ~halts (TM_from_str "1RB1RF_1LC1LG_0LE0RD_0RA0LB_1RD1RB_0RC1RA_---1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_17202_12 : ~halts (TM_from_str "1RB1RF_1LC1LG_0RA0LD_0LE0RD_1LB---_0LC0RC_0LF0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RG_0LA0RD_0RE0LD_1RB---_0RC0LC_0RF0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A E F [0] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=10 d1=11 d1a=- *)
Lemma sbc7_17202_13 : ~halts (TM_from_str "1RB1RF_1LC1LG_0RE0RD_0RC1RC_0RF0LF_1LB---_1RD0LA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A D C [0] [0] [1] [0] [1;0] [1;1] [1;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=010011 d1=010101 d1a=- *)
Lemma sbc7_17202_14 : ~halts (TM_from_str "1RB1RF_1LC1LG_1LA0LD_0LE0LB_1RC0LA_0RE0RA_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C F [0] [1] [0;0;1] [1] [0;1;0;0;1;1] [0;1;0;1;0;1] [0;0;1;0;0;1] (@nil Sym) [1;0;0;1] 15000%N. Qed.
