(* SBC7_20202.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20202) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20202_00 : ~halts (TM_from_str "1RB1RE_0LC0LG_1RA0LD_1LC1RD_1RF0RB_0RC0RE_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F B [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_20202_01 : ~halts (TM_from_str "1RB1RE_0LC0LG_1RA0LD_1LC1RD_1RF1RB_1RA1RG_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G B [0] [1] [1;1] [1] [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20202_02 : ~halts (TM_from_str "1RB1RE_0LC0LG_1RE1LD_1LB0RF_0RD---_0LC1LG_0RA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC0RG_1LE1RD_1RB0LF_0LD---_0RC1RG_0LA0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_20202_03 : ~halts (TM_from_str "1RB1RE_0LC0LG_1RE1LD_1LB1LE_0RA0LF_---0RC_0LC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC0RG_1LE1RD_1RB1RE_0LA0RF_---0LC_0RC1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_20202_04 : ~halts (TM_from_str "1RB1RE_0LC0LG_1RE1LD_1LB1LE_0RA1LF_---0RA_0LC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC0RG_1LE1RD_1RB1RE_0LA1RF_---0LA_0RC1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=110 d1=111 d1a=- *)
Lemma sbc7_20202_05 : ~halts (TM_from_str "1RB1RE_0LC0RA_---1LD_1RA0LF_0RD1RB_0LE1RG_1LG1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A B [0] [0] [1] [0] [1;1;0] [1;1;1] [1;1;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=111110 d1=111111 d1a=- *)
Lemma sbc7_20202_06 : ~halts (TM_from_str "1RB1RE_0LC0RA_0RE1RD_1RC1LG_1LC0LF_1LD1LA_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC0LA_0LE1LD_1LC1RG_1RC0RF_1RD1RA_---1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B F E [1] [0] [0;1;1] [0] [1;1;1;1;1;0] [1;1;1;1;1;1] [0;1;1;0;1;1] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=010110 d1=000110 d1a=- *)
Lemma sbc7_20202_07 : ~halts (TM_from_str "1RB1RE_0LC0RA_1LD1LC_1LA0LG_0RF0LB_0RD0LB_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC0LA_1RD1RC_1RA0RG_0LF0RB_0LD0RB_1RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F C E [0] [0] [1;0] [0] [0;1;0;1;1;0] [0;0;0;1;1;0] [1;0;1;0;1;0] (@nil Sym) [1;0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=110 d1=111 d1a=- *)
Lemma sbc7_20202_08 : ~halts (TM_from_str "1RB1RE_0LC0RA_1LG1LD_1RA0LF_0RD1RB_0LE0RC_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A B [0] [0] [1] [0] [1;1;0] [1;1;1] [1;1;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=110 d1=111 d1a=- *)
Lemma sbc7_20202_09 : ~halts (TM_from_str "1RB1RE_0LC0RA_1LG1LD_1RA0LF_0RD1RB_0LE1RC_---1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A B [0] [0] [1] [0] [1;1;0] [1;1;1] [1;1;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_20202_10 : ~halts (TM_from_str "1RB1RE_0LC0RA_1RA1LD_0LE1RE_1RF0RG_0LE0RB_1LB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C B F [0] [1] [1;1;0] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_20202_11 : ~halts (TM_from_str "1RB1RE_0LC0RB_1RE0LD_1LA---_0RF0LE_1LD0RG_0RA1RD") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat E G E [0] [0] [0;1] [0] [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=1101 d1=0101 d1a=1 *)
Lemma sbc7_20202_12 : ~halts (TM_from_str "1RB1RE_0LC0RC_0LA1RD_1RE0RD_1LF0RA_---0LG_1LF1LC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat G E B [0] [1] [1;0] [1] [1;1;0;1] [0;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=010 d1=011 d1a=- *)
Lemma sbc7_20202_13 : ~halts (TM_from_str "1RB1RE_0LC0RC_0RA1LD_1RA1LF_1RD1RG_1LC0RG_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A G [1] [0] [1] [0] [0;1;0] [0;1;1] [1;1;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20202_14 : ~halts (TM_from_str "1RB1RE_0LC0RD_1RD1LA_1LE1RF_1LC0LC_---0RG_1RA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D G [1] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.
