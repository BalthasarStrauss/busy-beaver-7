(* SBC7_20317.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20317) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20317_00 : ~halts (TM_from_str "1RB1RF_1LC0RG_0LE0LD_0RB0LB_0RF0RB_0LG---_1RA1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B G [0] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20317_01 : ~halts (TM_from_str "1RB1RF_1LC0RG_0LE0LD_1RC0LB_0RF0RB_0LG---_1RA1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B G [0] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20317_02 : ~halts (TM_from_str "1RB1RF_1LC0RG_0LE0LD_1RC0LB_1RA0RF_1LC---_1RA1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B G [0] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20317_03 : ~halts (TM_from_str "1RB1RF_1LC0RG_0LE0LD_1RC0LF_1RA0RF_1LC---_1RA1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B G [0] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20317_04 : ~halts (TM_from_str "1RB1RF_1LC0RG_0LE1LD_1RE---_1RG0LF_0RB0LB_0RA0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011110 d1=001110 d1a=- *)
Lemma sbc7_20317_05 : ~halts (TM_from_str "1RB1RF_1LC0RG_0RA0LD_0LE0RE_0LB---_1RF0RC_0RC0LB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A F [0] [0] [0;1;0] [0] [0;1;1;1;1;0] [0;0;1;1;1;0] [0;1;0;1;0;0] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011110 d1=001110 d1a=- *)
Lemma sbc7_20317_06 : ~halts (TM_from_str "1RB1RF_1LC0RG_0RA0LD_0LE1LC_0LB---_1RF0RC_0RC0RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A F [0] [0] [0;1;0] [0] [0;1;1;1;1;0] [0;0;1;1;1;0] [0;1;0;1;0;0] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_20317_07 : ~halts (TM_from_str "1RB1RF_1LC0RG_0RD0LD_1RC0LE_1LF---_0LG1LC_1RA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LG_0LD0RD_1LC0RE_1RF---_0RG1RC_1LA0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G C F [0] [1] [1;1;0] [1] [1;0;1;0;0;1] [0;0;1;0;0;1] [1;1;0;1;1;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_20317_08 : ~halts (TM_from_str "1RB1RF_1LC0RG_0RG0LD_1LE1LC_1RA1RE_1RB---_1RA0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A B [0] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_20317_09 : ~halts (TM_from_str "1RB1RF_1LC0RG_1LD0LC_0LE0LE_1RF1LG_1RB---_0RD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LG_1RD0RC_0RE0RE_1LF1RG_1LB---_0LD0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B C E [1] [0] [1;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20317_10 : ~halts (TM_from_str "1RB1RF_1LC0RG_1LE0LD_0LB0RF_1RF1RC_1LC1RD_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D F [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_20317_11 : ~halts (TM_from_str "1RB1RF_1LC0RG_1LE0LD_1LE---_1RF1LF_0LC0RA_0LC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LG_1RE0RD_1RE---_1LF1RF_0RC0LA_0RC1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G C E [0] [0] [1;0] [0] [1;1;0;0] [1;1;0;1] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_20317_12 : ~halts (TM_from_str "1RB1RF_1LC0RG_1LE0LD_1LE---_1RF1LF_0LC0RA_0LD1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LG_1RE0RD_1RE---_1LF1RF_0RC0LA_0RD1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G C E [0] [0] [1;0] [0] [1;1;0;0] [1;1;0;1] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20317_13 : ~halts (TM_from_str "1RB1RF_1LC0RG_1RA1LD_0RE1LD_0RC0LB_1RB---_1RB1RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B E [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_20317_14 : ~halts (TM_from_str "1RB1RF_1LC0RG_1RC0LD_1LE1LC_1RA1RE_1RB---_1RA0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A B [0] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.
