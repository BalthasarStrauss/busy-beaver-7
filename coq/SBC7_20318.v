(* SBC7_20318.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20318) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_20318_00 : ~halts (TM_from_str "1RB1RF_1LC0RG_1RC0LD_1LE1LC_1RA1RE_1RB---_1RA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A B [0] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_20318_01 : ~halts (TM_from_str "1RB1RF_1LC0RG_1RC0LD_1LE1LC_1RA1RE_1RB---_1RA1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A B [0] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20318_02 : ~halts (TM_from_str "1RB1RF_1LC0RG_1RD0LB_0LB1RE_1RF0RA_0RC0RE_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B F A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20318_03 : ~halts (TM_from_str "1RB1RF_1LC0RG_1RD0LB_1LC1RE_1RF0RA_0RC0RE_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B F A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20318_04 : ~halts (TM_from_str "1RB1RF_1LC0RG_1RD0LB_1LC1RE_1RF0RA_0RC0RE_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B F A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20318_05 : ~halts (TM_from_str "1RB1RF_1LC0RG_1RE0LD_0LB---_0RB1LA_0RD1LE_0RA0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G B [1] [0] [1] [0] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_20318_06 : ~halts (TM_from_str "1RB1RF_1LC0RG_1RE1LD_0LC1LD_0RA0RE_0RB1RE_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;1] [0] [0;1;1;0] [1;1;1;0] [1;1;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1110 d1a=11 *)
Lemma sbc7_20318_07 : ~halts (TM_from_str "1RB1RF_1LC0RG_1RF0LD_0LE---_1LC0LG_0LG1RC_0RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F G [0] [1] [0;1] [1] [0;0;1;0] [1;1;1;0] [0;1;0;1] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1011 d1a=1011 *)
Lemma sbc7_20318_08 : ~halts (TM_from_str "1RB1RF_1LC0RG_1RF0LD_0LE---_1LC0LG_0LG1RG_0RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G F [0] [0] [0;1] [0] [1;0;0;0] [1;0;1;1] [0;1;0;1] [1;0;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20318_09 : ~halts (TM_from_str "1RB1RF_1LC0RG_1RF1LD_0RE1LD_1RA0LB_1LB0RE_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20318_10 : ~halts (TM_from_str "1RB1RF_1LC1LA_0LE0LD_1RE---_0LB1LB_1RG0RF_1LE1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RA_0RE0RD_1LE---_0RB1RB_1LG0LF_1RE1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C B [0] [1] [0] [1] [0;0;1] [1;1;1] [0;0;0] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_20318_11 : ~halts (TM_from_str "1RB1RF_1LC1LA_1LE0LD_0LC---_1RF1LF_0LG0RE_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RA_1RE0RD_0RC---_1LF1RF_0RG0LE_0RC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D F [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_20318_12 : ~halts (TM_from_str "1RB1RF_1LC1LB_0LE1LD_1LE1LF_1RF0LB_0RG0RA_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RB_0RE1RD_1RE1RF_1LF0RB_0LG0LA_---0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A C E [0] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_20318_13 : ~halts (TM_from_str "1RB1RF_1LC1LB_1LE0LD_0RB---_1RF0LG_1LF0RA_1LC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RB_1RE0RD_0LB---_1LF0RG_1RF0LA_1RC0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_20318_14 : ~halts (TM_from_str "1RB1RF_1LC1LB_1RA1LD_1LE0LG_1LA0LB_0RD0RA_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC1RB_1LA1RD_1RE0RG_1RA0RB_0LD0LA_1LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A C E [0] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.
