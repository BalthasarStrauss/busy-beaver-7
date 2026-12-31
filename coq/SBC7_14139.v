(* SBC7_14139.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14139) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_14139_00 : ~halts (TM_from_str "1RB0LF_0LC1RD_0LA1LA_1LB1RE_1RF0RG_0LE1RF_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E F [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_14139_01 : ~halts (TM_from_str "1RB0LF_0LC1RD_0RA1LD_0LE0RE_1LB1RF_0RG---_0RB1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B B D [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_14139_02 : ~halts (TM_from_str "1RB0LF_0LC1RD_0RA1RD_1RE0RG_1LA0RB_1LA1LC_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B E [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14139_03 : ~halts (TM_from_str "1RB0LF_0LC1RD_1LA0LC_1RE0RG_0RA0RD_1LA1RC_---1RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14139_04 : ~halts (TM_from_str "1RB0LF_0LC1RD_1LA0LC_1RE0RG_0RA0RD_1LA1RF_---1RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14139_05 : ~halts (TM_from_str "1RB0LF_0LC1RD_1LA0LC_1RE1RG_0RA0RD_1LA1RC_---0LE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14139_06 : ~halts (TM_from_str "1RB0LF_0LC1RD_1LA0LC_1RE1RG_0RA0RD_1LA1RF_---0LE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_14139_07 : ~halts (TM_from_str "1RB0LF_0LC1RD_1LA0LD_0RE---_1LF0RG_1RG0LF_0RB1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F E B [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14139_08 : ~halts (TM_from_str "1RB0LF_0LC1RD_1LA0RD_0RE---_1LF0RG_1RG0LF_0RB1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14139_09 : ~halts (TM_from_str "1RB0LF_0LC1RD_1LA1RD_0RE---_1LF0RG_1RG0LF_0RB1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_14139_10 : ~halts (TM_from_str "1RB0LF_0LC1RD_1LD0RD_0RE0LF_1LB1RA_0RC0LG_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_14139_11 : ~halts (TM_from_str "1RB0LF_0LC1RD_1LD0RD_0RE0RG_1LF1RA_0LC0LD_---1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_14139_12 : ~halts (TM_from_str "1RB0LF_0LC1RD_1LD0RD_0RE1RF_1LB1RA_---1LG_0LC1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=0110 d1=0010 d1a=- *)
Lemma sbc7_14139_13 : ~halts (TM_from_str "1RB0LF_0LC1RD_1LG1LD_1RE1LF_1RA0RD_---0LG_1RE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC1LD_1RG1RD_1LE1RF_1LA0LD_---0RG_1LE0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E C G [1] [0] [1] [0] [0;1;1;0] [0;0;1;0] [1;1;1;1] (@nil Sym) [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1011 d1=1010 d1a=1 *)
Lemma sbc7_14139_14 : ~halts (TM_from_str "1RB0LF_0LC1RD_1RB0RD_1RE---_1LA0RC_1LG0RB_0RG0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G D C [1] [1] [0;1] [1] [1;0;1;1] [1;0;1;0] [0;1;0;1] [1] [0;1;1] 15000%N. Qed.
