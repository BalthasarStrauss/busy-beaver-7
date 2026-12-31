(* SBC7_13784.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13784) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=1 d0=0001 d1=1101 d1a=11 *)
Lemma sbc7_13784_00 : ~halts (TM_from_str "1RB0LD_1RC1LE_1LD0LG_1LF1LB_0LC1RE_0RG---_0LB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1RE_1RD0RG_1RF1RB_0RC1LE_0LG---_0RB0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat B E G [1] [1] [0;1] [1] [0;0;0;1] [1;1;0;1] [0;1;0;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13784_01 : ~halts (TM_from_str "1RB0LD_1RC1LE_1LD0RE_0LB1RC_0LF0RD_0RC1LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1RE_1RD0LE_0RB1LC_0RF0LD_0LC1RG_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E B F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13784_02 : ~halts (TM_from_str "1RB0LD_1RC1LE_1LD0RF_0RB1LB_1RA0RG_1RE---_0RC0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_13784_03 : ~halts (TM_from_str "1RB0LD_1RC1LE_1RD0RC_1LB1RF_0LD0RB_0RA0RG_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B C G [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13784_04 : ~halts (TM_from_str "1RB0LD_1RC1LE_1RD0RG_1LA1LE_0RA1RF_0RD0RB_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C F [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13784_05 : ~halts (TM_from_str "1RB0LD_1RC1LE_1RD0RG_1LA1LE_0RA1RF_1LA0RB_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13784_06 : ~halts (TM_from_str "1RB0LD_1RC1LE_1RD0RG_1LA1LE_0RA1RF_1LG0RB_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B G [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_13784_07 : ~halts (TM_from_str "1RB0LD_1RC1LF_0LA---_1LA1LE_0RA1RG_1RE1RF_1LD0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_13784_08 : ~halts (TM_from_str "1RB0LD_1RC1LF_0LA---_1LA1LE_0RA1RG_1RE1RF_1LG0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_13784_09 : ~halts (TM_from_str "1RB0LD_1RC1LF_0LD0RA_1LE1RD_0RD0LA_---0LG_1RG0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A B [0] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_13784_10 : ~halts (TM_from_str "1RB0LD_1RC1LF_0LD0RA_1LE1RD_0RF0LA_---0LG_1RG0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A B [0] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1111 d1a=11 *)
Lemma sbc7_13784_11 : ~halts (TM_from_str "1RB0LD_1RC1LF_0LD0RA_1LE1RD_1RF0LA_---1RG_0RB1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [0] [0;1] [0] [1;1;1;0] [1;1;1;1] [0;1;0;1] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13784_12 : ~halts (TM_from_str "1RB0LD_1RC1LF_0RD---_1LE1RG_0LB0RC_0LG0RA_0RE1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_13784_13 : ~halts (TM_from_str "1RB0LD_1RC1LF_0RD1RA_1LE0RA_1LB0LG_0RD0RA_---0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B C B [1] [1] [1;0] [1] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_13784_14 : ~halts (TM_from_str "1RB0LD_1RC1LF_0RD1RA_1LE0RA_1LB0LG_0RD0RA_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B C B [1] [1] [1;0] [1] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;1;1] 15000%N. Qed.
