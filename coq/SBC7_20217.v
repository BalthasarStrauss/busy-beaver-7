(* SBC7_20217.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20217) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_20217_00 : ~halts (TM_from_str "1RB1RE_0RC0RA_1RD0LD_1LC1RE_1RF0RG_1RA1LF_---0LF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F E G [1] [1] [1;1;1] [1] [0;1;1;1] [1;1;1;1] [1;1;1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_20217_01 : ~halts (TM_from_str "1RB1RE_0RC0RA_1RD0LD_1LC1RE_1RF1RG_1RA1LF_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F E G [1] [1] [1;1;1] [1] [0;1;1;1] [1;1;1;1] [1;1;1;1] [1] [1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_20217_02 : ~halts (TM_from_str "1RB1RE_0RC0RA_1RD0LD_1LC1RE_1RF1RG_1RD1LF_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F E G [1] [1] [1;1;1] [1] [0;1;1;1] [1;1;1;1] [1;1;1;1] [1] [1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20217_03 : ~halts (TM_from_str "1RB1RE_0RC0RA_1RD0LF_0RE1RG_0LF0LB_1LC1RF_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F B E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20217_04 : ~halts (TM_from_str "1RB1RE_0RC0RA_1RD0LF_1RE1RG_0LC0LB_1LC1RF_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F B E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20217_05 : ~halts (TM_from_str "1RB1RE_0RC0RA_1RD0LG_0LA1RA_1RF0LB_0LC---_1LC1RG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G B E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20217_06 : ~halts (TM_from_str "1RB1RE_0RC0RA_1RD0LG_0RE1RA_0LF0LB_0LG---_1LC1RG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G B E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20217_07 : ~halts (TM_from_str "1RB1RE_0RC0RA_1RD0LG_0RE1RA_0LF0LB_1LC---_1LC1RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G B E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20217_08 : ~halts (TM_from_str "1RB1RE_0RC0RA_1RD0LG_0RE1RA_1LF0LB_0RC---_1LC1RG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G B E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20217_09 : ~halts (TM_from_str "1RB1RE_0RC0RB_1LD0RA_0RD1LE_0LF---_1LG0LC_1RC0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G A B [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20217_10 : ~halts (TM_from_str "1RB1RE_0RC0RB_1LD0RA_0RE---_0LF1LE_1LG0LC_1RC0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G A B [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_20217_11 : ~halts (TM_from_str "1RB1RE_0RC0RB_1LD1RG_0LE---_1LF1RA_0RF0LG_0LA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B G [1] [0] [0;1] [0] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20217_12 : ~halts (TM_from_str "1RB1RE_0RC0RC_1RD0LF_1RE0RG_1LC0RC_0LA0LF_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C G [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20217_13 : ~halts (TM_from_str "1RB1RE_0RC0RC_1RD0LF_1RE0RG_1LF0RC_0LA0LF_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C G [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_20217_14 : ~halts (TM_from_str "1RB1RE_0RC0RC_1RD1RG_1LA1LB_0LB0LF_0LD1LF_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D D B [0] [1] [1;0;0] [1] [0;0;1;0;1;0] [0;1;1;0;1;0] [1;0;0;1;0;0] [0;1] [1;0;1;0] 15000%N. Qed.
