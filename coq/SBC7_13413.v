(* SBC7_13413.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13413) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_13413_00 : ~halts (TM_from_str "1RB0LC_0LC1RD_1LE1LA_1RE1RF_0RB1RF_0RB0RG_1LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B E [0] [0] [1;0] [0] [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_13413_01 : ~halts (TM_from_str "1RB0LC_0LC1RD_1LE1LA_1RE1RF_0RB1RF_0RB1RG_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B E [0] [0] [1;0] [0] [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_13413_02 : ~halts (TM_from_str "1RB0LC_0LC1RD_1LF0LD_0RE1RG_1LB1RA_0RE1LF_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_13413_03 : ~halts (TM_from_str "1RB0LC_0LC1RD_1LF0RD_1RE---_1LA0LG_0LG0LC_0RA1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A D [1] [0] [0;1] [0] [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_13413_04 : ~halts (TM_from_str "1RB0LC_0LC1RD_1LF0RD_1RE---_1LA0RA_1LG0LC_1RG1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D A [1] [1] [0;1] [1] [1;0;1;1] [1;0;1;0] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_13413_05 : ~halts (TM_from_str "1RB0LC_0LC1RD_1LF0RD_1RE---_1LA0RG_0RF0LE_1RB0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B E [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_13413_06 : ~halts (TM_from_str "1RB0LC_0LC1RD_1LF0RD_1RE---_1LF0RA_1LG0LC_1RG1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D A [1] [1] [0;1] [1] [1;0;1;1] [1;0;1;0] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13413_07 : ~halts (TM_from_str "1RB0LC_0LC1RE_0LE0RD_1LA---_1LF1LG_0LD0LE_0LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RC1LE_0RE0LD_1RA---_1RF1RG_0RD0RE_0RA0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat E E A [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13413_08 : ~halts (TM_from_str "1RB0LC_0LC1RE_1LA0RD_1LB1RF_1RF---_0RB0RG_1RF0RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C F D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13413_09 : ~halts (TM_from_str "1RB0LC_0LC1RE_1LA0RD_1LB1RF_1RF1LG_0RB0RE_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C F D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13413_10 : ~halts (TM_from_str "1RB0LC_0LC1RE_1LA1RD_1LA0LF_1RF---_0RB0RG_1RF1RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C F D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13413_11 : ~halts (TM_from_str "1RB0LC_0LC1RE_1LA1RD_1LA0LF_1RF1LG_0RB0RE_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C F D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13413_12 : ~halts (TM_from_str "1RB0LC_0LC1RE_1LA1RD_1LA0RE_1RF0RG_0RA1LC_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13413_13 : ~halts (TM_from_str "1RB0LC_0LC1RE_1LA1RD_1LA0RE_1RF1RG_0RA1LC_---0LD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13413_14 : ~halts (TM_from_str "1RB0LC_0LC1RE_1LA1RD_1LA0RF_1RD---_1RD1RG_0RA0LD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C D G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.
