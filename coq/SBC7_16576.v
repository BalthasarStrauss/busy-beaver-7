(* SBC7_16576.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16576) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_16576_00 : ~halts (TM_from_str "1RB1LG_1RC1LD_0LD0RA_0LE0RD_1LB0LF_0RD---_0LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC1RD_0RD0LA_0RE0LD_1RB0RF_0LD---_0RA0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F D [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_16576_01 : ~halts (TM_from_str "1RB1LG_1RC1LD_0LD0RA_0LE0RD_1LB0LF_0RD---_0LG1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC1RD_0RD0LA_0RE0LD_1RB0RF_0LD---_0RG1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F D [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_16576_02 : ~halts (TM_from_str "1RB1LG_1RC1LD_0LD0RA_0LE0RD_1LB0LF_1LB---_0LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC1RD_0RD0LA_0RE0LD_1RB0RF_1RB---_0RA0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F D [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_16576_03 : ~halts (TM_from_str "1RB1LG_1RC1LD_0LD0RA_0LE0RD_1LB0LF_1LB---_0LG1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC1RD_0RD0LA_0RE0LD_1RB0RF_1RB---_0RG1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F D [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_16576_04 : ~halts (TM_from_str "1RB1LG_1RC1LD_0LD0RA_0LE0RD_1LB0LF_1RC---_0LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC1RD_0RD0LA_0RE0LD_1RB0RF_1LC---_0RA0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F D [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_16576_05 : ~halts (TM_from_str "1RB1LG_1RC1LD_0LD0RA_0LE0RD_1LB0LF_1RC---_0LG1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC1RD_0RD0LA_0RE0LD_1RB0RF_1LC---_0RG1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F D [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16576_06 : ~halts (TM_from_str "1RB1LG_1RC1LD_0RD---_0LE0RG_1RF0LG_1LF0RA_0LB1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC1RD_0LD---_0RE0LG_1LF0RG_1RF0LA_0RB1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16576_07 : ~halts (TM_from_str "1RB1LG_1RC1LD_0RD---_1RE1RF_0LB1LF_1RA0LB_0RD0RG") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16576_08 : ~halts (TM_from_str "1RB1LG_1RC1LD_0RD0LE_1LE0RE_0LB1RF_0LD0LA_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC1RD_0LD0RE_1RE0LE_0RB1LF_0RD0RA_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=111000 d1=111001 d1a=- *)
Lemma sbc7_16576_09 : ~halts (TM_from_str "1RB1LG_1RC1LD_0RD0RC_0RE0LF_1LA1RA_0LB0LA_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D C A [1] [0] [0;0;1] [0] [1;1;1;0;0;0] [1;1;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [1;0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_16576_10 : ~halts (TM_from_str "1RB1LG_1RC1LD_1LB0RF_1LA1RE_0LC0LE_0RA0RC_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D C F [1] [0] [1] [0] [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;0;0;0;1] (@nil Sym) [0;1;1;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_16576_11 : ~halts (TM_from_str "1RB1LG_1RC1LD_1LD0RA_0LE0RE_1LB0RF_0LG0RG_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC1RD_1RD0LA_0RE0LE_1RB0LF_0RG0LG_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [1] [0] [1;0] [0] [1;1;0;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_16576_12 : ~halts (TM_from_str "1RB1LG_1RC1LD_1LD0RA_0RA0RE_1LB0RF_0LG0RG_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC1RD_1RD0LA_0LA0LE_1RB0LF_0RG0LG_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [1] [0] [1;0] [0] [1;1;0;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_16576_13 : ~halts (TM_from_str "1RB1LG_1RC1LE_1LD0RA_0LG0LB_1LF1RD_0LA---_1RG0RC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G C A [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16576_14 : ~halts (TM_from_str "1RB1LG_1RC1LE_1LD1RC_0LB1RE_0LF0RC_0LA0LD_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC1RE_1RD1LC_0RB1LE_0RF0LC_0RA0RD_1RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat C B F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
