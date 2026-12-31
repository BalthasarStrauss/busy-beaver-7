(* SBC7_20244.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20244) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_20244_00 : ~halts (TM_from_str "1RB1RE_1LC1LC_0RD1LD_1RA0LF_0RC0LC_1LG0LC_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D C E [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_20244_01 : ~halts (TM_from_str "1RB1RE_1LC1LC_0RD1LD_1RA0LG_0RC1RF_0LG---_1LD0LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D C E [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_20244_02 : ~halts (TM_from_str "1RB1RE_1LC1LC_0RD1LD_1RA0LG_0RC1RF_0LG---_1LE0LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D C E [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_20244_03 : ~halts (TM_from_str "1RB1RE_1LC1LC_1RD0LB_1RA1LD_---0RF_1RC1RG_1RF0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F G [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_20244_04 : ~halts (TM_from_str "1RB1RE_1LC1LC_1RD0LB_1RA1LD_---0RF_1RC1RG_1RF1LA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F G [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_20244_05 : ~halts (TM_from_str "1RB1RE_1LC1LC_1RD0LB_1RA1LD_---1LF_1RC1RG_1RF0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F G [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=010110 d1=110110 d1a=11 *)
Lemma sbc7_20244_06 : ~halts (TM_from_str "1RB1RE_1LC1LC_1RF1LD_0LE0LB_1RA1LG_0LB0RE_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1RC_1LF1RD_0RE0RB_1LA1RG_0RB0LE_---0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A B E [1] [0] [1;1;0] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [1;1;0;1;1;0] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_20244_07 : ~halts (TM_from_str "1RB1RE_1LC1LC_1RF1LD_1RA0LC_0RG0RD_0LB1RD_---0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G A [0] [0] [1;0] [0] [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_20244_08 : ~halts (TM_from_str "1RB1RE_1LC1LD_0LE1LD_0RA0LF_1RD0LD_0RB0RG_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D B [0] [1] [1;0] [1] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_20244_09 : ~halts (TM_from_str "1RB1RE_1LC1LD_0LF1LA_0RF0RA_1RD0RB_1RA0RG_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B D [0] [1] [1;0] [1] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_20244_10 : ~halts (TM_from_str "1RB1RE_1LC1LD_0RG1LD_0LE0LF_0RA0LC_1RE---_1LB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1RD_0LG1RD_0RE0RF_0LA0RC_1LE---_1RB1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [1] [1;0] [1] [1;0;1;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_20244_11 : ~halts (TM_from_str "1RB1RE_1LC1LD_1RA1RD_0RE0LB_1RG0RF_0LD---_1LD1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B G E [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_20244_12 : ~halts (TM_from_str "1RB1RE_1LC1LD_1RA1RD_0RE0LB_1RG0RF_1RG---_1LD1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B G E [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20244_13 : ~halts (TM_from_str "1RB1RE_1LC1LE_0LE0RD_0RF0LB_1RF1LC_0RA0LG_---0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20244_14 : ~halts (TM_from_str "1RB1RE_1LC1LE_0LE0RD_0RG0LB_1RF1LC_0RA0LC_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
