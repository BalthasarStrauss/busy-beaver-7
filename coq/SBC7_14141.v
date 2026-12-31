(* SBC7_14141.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14141) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14141_00 : ~halts (TM_from_str "1RB0LF_0LC1RE_1LA0LD_0RB0RG_1RD---_1LA1RF_1RD1RC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F D C [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14141_01 : ~halts (TM_from_str "1RB0LF_0LC1RE_1LA0RD_1LB0RE_1RD0RA_1LG---_0RD1LD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C D A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14141_02 : ~halts (TM_from_str "1RB0LF_0LC1RE_1LA0RD_1LC---_1LG0RD_0RB1RG_0RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E F [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14141_03 : ~halts (TM_from_str "1RB0LF_0LC1RE_1LA1LD_0RB0RG_1RC---_1RD0LF_0LC0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14141_04 : ~halts (TM_from_str "1RB0LF_0LC1RE_1LA1LD_0RB0RG_1RC---_1RD0LF_0LD0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=110 d1=010 d1a=- *)
Lemma sbc7_14141_05 : ~halts (TM_from_str "1RB0LF_0LC1RE_1LE1LD_1LA1LF_1RA0RB_0LG0LC_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC1LE_1RE1RD_1RA1RF_1LA0LB_0RG0RC_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A C F [1] [0] [1] [0] [1;1;0] [0;1;0] [1;1;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14141_06 : ~halts (TM_from_str "1RB0LF_0LC1RE_1RB0LD_1LC1RD_1RF---_0RC0RG_1RF1RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14141_07 : ~halts (TM_from_str "1RB0LF_0LC1RE_1RB0LD_1LC1RD_1RF0RG_0RA0RE_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_14141_08 : ~halts (TM_from_str "1RB0LF_0LC1RE_1RD0LD_1LA0RE_1RC1RB_---0LG_1LA1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G C E [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_14141_09 : ~halts (TM_from_str "1RB0LF_0LC1RE_1RD0LD_1LA0RE_1RC1RB_---1LG_0RE0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D C [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_14141_10 : ~halts (TM_from_str "1RB0LF_0LC1RE_1RD0LD_1LA0RF_1RC---_1RC0LG_0RA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D C [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_14141_11 : ~halts (TM_from_str "1RB0LF_0LC1RE_1RD0LD_1LA0RF_1RC---_1RC0LG_0RA1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D C [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=10011 d1=11111 d1a=111 *)
Lemma sbc7_14141_12 : ~halts (TM_from_str "1RB0LF_0LC1RE_1RD0RB_0LE0RC_1RG1RF_1LA1RD_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F F C [0] [1] [1;1;1] [1] [1;0;0;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_14141_13 : ~halts (TM_from_str "1RB0LF_0LC1RE_1RD0RB_1LD1LA_1RG1LA_0RE1LF_---0RC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F C E [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_14141_14 : ~halts (TM_from_str "1RB0LF_0LC1RE_1RD0RB_1LE0RC_0RG1LA_0RE1LF_---1LC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F C E [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.
