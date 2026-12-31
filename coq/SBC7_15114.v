(* SBC7_15114.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15114) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_15114_00 : ~halts (TM_from_str "1RB0RG_0LC1RF_1LE1LD_0LC0RB_0RE1RA_0RD1LE_1LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_15114_01 : ~halts (TM_from_str "1RB0RG_0LC1RF_1LE1LD_0LC0RB_0RE1RA_0RD1LE_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15114_02 : ~halts (TM_from_str "1RB0RG_0LC1RF_1RD0LB_1RE0RE_1RA1RA_1LC---_1LC0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15114_03 : ~halts (TM_from_str "1RB0RG_0LC1RF_1RD0LC_1LE0RA_---0LF_1RG1RB_0RB1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15114_04 : ~halts (TM_from_str "1RB0RG_0LC1RF_1RE1LD_1LB0RB_0RD0LG_0LA0LE_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC1LF_1LE1RD_1RB0LB_0LD0RG_0RA0RE_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15114_05 : ~halts (TM_from_str "1RB0RG_0LC1RG_---1LD_0LE0RA_1LF0LF_1RG0RC_1LD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_15114_06 : ~halts (TM_from_str "1RB0RG_0LC1RG_---1RD_1LE1RE_0RA0LF_1LA1RF_1RD0LB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F D A [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_15114_07 : ~halts (TM_from_str "1RB0RG_0LC1RG_0RA1LD_0LE0LA_0LF---_1RC0RA_1LF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G B [0] [0] [1;0] [0] [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15114_08 : ~halts (TM_from_str "1RB0RG_0LC1RG_1LB1LD_0LE0LA_0LF---_1RC0RA_1LF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B G [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15114_09 : ~halts (TM_from_str "1RB0RG_0LC1RG_1LE0RD_0RB1RE_0LF---_1RD0LA_0RC0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15114_10 : ~halts (TM_from_str "1RB0RG_0LC1RG_1RE1LD_0LE0LA_0LF---_1RC0RA_1LF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B G [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15114_11 : ~halts (TM_from_str "1RB0RG_0LC1RG_1RE1LD_1LB0LF_0RD1LA_0RC0LB_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC1LG_1LE1RD_1RB0RF_0LD1RA_0LC0RB_---0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15114_12 : ~halts (TM_from_str "1RB0RG_0RC---_0LD0RA_1RE0LE_0RF1LC_1LC1RD_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat D F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15114_13 : ~halts (TM_from_str "1RB0RG_0RC---_0LD0RA_1RE0LG_0RF1LC_1LC1RD_0RF1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_15114_14 : ~halts (TM_from_str "1RB0RG_0RC---_0LD0RB_1RE0LA_0RF0LE_1LC1RA_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B A [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.
