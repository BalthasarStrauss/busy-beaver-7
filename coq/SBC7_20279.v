(* SBC7_20279.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20279) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=011 d1=111 d1a=1 *)
Lemma sbc7_20279_00 : ~halts (TM_from_str "1RB1RF_0LC0LC_---1LD_1LE0LB_1RA0RC_1RE1RG_1LE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F G [1] [1] [1;1] [1] [0;1;1] [1;1;1] [1;1;1] [1] [1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=011 d1=111 d1a=1 *)
Lemma sbc7_20279_01 : ~halts (TM_from_str "1RB1RF_0LC0LC_---1LD_1LE0LB_1RA0RC_1RE1RG_1LF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F G [1] [1] [1;1] [1] [0;1;1] [1;1;1] [1;1;1] [1] [1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20279_02 : ~halts (TM_from_str "1RB1RF_0LC0LC_0LB1LD_1LE0LC_1RA0RC_1RG0RA_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_20279_03 : ~halts (TM_from_str "1RB1RF_0LC0LC_0RA1LD_0LE1RB_1LC0RC_1RG---_1RE1RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E A G [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_20279_04 : ~halts (TM_from_str "1RB1RF_0LC0LC_0RG1LD_1LE0LB_1RA0RC_0RE0RA_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A F [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20279_05 : ~halts (TM_from_str "1RB1RF_0LC0LC_1LD1LC_1RE1RB_1LB1RA_0RE0RG_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_20279_06 : ~halts (TM_from_str "1RB1RF_0LC0LC_1LD1LC_1RE1RB_1LC1RA_0RE0RG_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G F [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_20279_07 : ~halts (TM_from_str "1RB1RF_0LC0LC_1RE1LD_0LC1LD_1RA0RB_0RE0RG_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D G F [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20279_08 : ~halts (TM_from_str "1RB1RF_0LC0LC_1RG1LD_1LE0LB_1RA0RC_0RE0RA_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=011 d1=111 d1a=1 *)
Lemma sbc7_20279_09 : ~halts (TM_from_str "1RB1RF_0LC0LC_1RG1LD_1LE0LB_1RA0RC_0RE0RB_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F B [1] [1] [1;1] [1] [0;1;1] [1;1;1] [1;1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=011 d1=111 d1a=1 *)
Lemma sbc7_20279_10 : ~halts (TM_from_str "1RB1RF_0LC0LC_1RG1LD_1LE0LB_1RA0RC_1RE0RB_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F B [1] [1] [1;1] [1] [0;1;1] [1;1;1] [1;1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20279_11 : ~halts (TM_from_str "1RB1RF_0LC0LC_1RG1LD_1LE0LC_1RA0RC_0RE0RA_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=011 d1=010 d1a=- *)
Lemma sbc7_20279_12 : ~halts (TM_from_str "1RB1RF_0LC0LD_1LD0LD_1RA1LE_1LC0RA_1RE0RG_---1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A G [1] [1] [1] [1] [0;1;1] [0;1;0] [1;1;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=111110 d1a=11 *)
Lemma sbc7_20279_13 : ~halts (TM_from_str "1RB1RF_0LC0LD_1LF1LD_0RE0LB_1RA0RD_1RG---_0RE0LA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C E G [0] [0] [0;1;0] [0] [0;0;1;1;1;0] [1;1;1;1;1;0] [0;1;0;0;1;0] [1;1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=111110 d1a=11 *)
Lemma sbc7_20279_14 : ~halts (TM_from_str "1RB1RF_0LC0LD_1LF1LD_0RE0LB_1RA0RD_1RG---_0RE1RG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C E G [0] [0] [0;1;0] [0] [0;0;1;1;1;0] [1;1;1;1;1;0] [0;1;0;0;1;0] [1;1] [1;1;1;0] 15000%N. Qed.
