(* SBC7_20188.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20188) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_20188_00 : ~halts (TM_from_str "1RB1RD_1RC1LF_1LD---_0RD0RE_1RA0LF_1RG1LE_0LB1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A D [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_20188_01 : ~halts (TM_from_str "1RB1RD_1RC1LF_1LD1RE_0RG1RE_0RA0LB_1RA1LC_---0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D E [1] [1] [0;1] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1] [1;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_20188_02 : ~halts (TM_from_str "1RB1RD_1RC1LF_1LD1RE_1RG1RE_0RA0LB_1RA1LC_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D E [1] [1] [0;1] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1] [1;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=11 *)
Lemma sbc7_20188_03 : ~halts (TM_from_str "1RB1RD_1RC1LF_1RD0RC_1LE0RB_---0LB_0RG0LG_0LA0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=11 *)
Lemma sbc7_20188_04 : ~halts (TM_from_str "1RB1RD_1RC1LF_1RD0RC_1LE0RB_---0LB_1RF0LG_0LA1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_20188_05 : ~halts (TM_from_str "1RB1RD_1RC1LF_1RD0RC_1LE0RB_0RA0LB_0RF0LG_1LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_20188_06 : ~halts (TM_from_str "1RB1RD_1RC1LF_1RD0RG_1LE0RB_0RA0LB_0RF0LD_1LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_20188_07 : ~halts (TM_from_str "1RB1RD_1RC1LF_1RD0RG_1LE0RB_0RA0LB_0RF0LD_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_20188_08 : ~halts (TM_from_str "1RB1RD_1RC1LF_1RD0RG_1LE0RB_0RA0LB_0RF0LG_1LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_20188_09 : ~halts (TM_from_str "1RB1RD_1RC1LG_0LA1RF_1LE---_1LB0LE_1LC0RB_0LF0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC1RG_0RA1LF_1RE---_1RB0RE_1RC0LB_0RF0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C E D [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_20188_10 : ~halts (TM_from_str "1RB1RD_1RC1LG_1LD0RF_0LE0RA_1LF0LE_1RG1LD_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC1RG_1RD0LF_0RE0LA_1RF0RE_1LG1RD_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E F [1] [0] [1;0] [0] [1;1;0;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_20188_11 : ~halts (TM_from_str "1RB1RD_1RC1RB_0RD0RF_0LE1LE_1LA0LD_0RB0RG_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B F [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_20188_12 : ~halts (TM_from_str "1RB1RD_1RC1RB_0RD0RF_0LE1LE_1LA0LD_0RB0RG_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B F [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_20188_13 : ~halts (TM_from_str "1RB1RD_1RC1RB_1LA0RF_0LC1LE_1LA0LD_0RB0RG_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C B [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_20188_14 : ~halts (TM_from_str "1RB1RD_1RC1RB_1LA0RF_0LE1LE_1LA0LD_0RB0RG_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B F [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.
