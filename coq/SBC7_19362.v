(* SBC7_19362.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19362) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_19362_00 : ~halts (TM_from_str "1RB1LB_0RC0LF_1LD0LA_0RD1RE_1LB0RG_1LC---_0RC0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B G C [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_19362_01 : ~halts (TM_from_str "1RB1LB_0RC0LF_1LD0LA_1RD1RE_1LB0RB_1LG1LC_---1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B B C [1] [0] [0;1] [0] [1;1;1;0] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_19362_02 : ~halts (TM_from_str "1RB1LB_0RC0LF_1LD1RE_0LC0LF_0RB0RD_1LG---_1RC0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B B E [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_19362_03 : ~halts (TM_from_str "1RB1LB_0RC0LF_1LD1RE_0LC1RA_0RB0RD_1LG---_1RC0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B B E [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_19362_04 : ~halts (TM_from_str "1RB1LB_0RC0LF_1LD1RG_0LE---_1LF0LB_0RA0RB_1RF1RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E C F [0] [0] [1;0] [0] [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19362_05 : ~halts (TM_from_str "1RB1LB_0RC0LF_1RD0LA_1LE0RG_---1LF_1LB0LA_0RA1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0RF_1LD0RA_1RE0LG_---1RF_1RB0RA_0LA1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C B A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=1000 d1=1011 d1a=1011 *)
Lemma sbc7_19362_06 : ~halts (TM_from_str "1RB1LB_0RC0LF_1RD0RE_1LA---_1RC1LE_1LG0LG_0LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0RF_1LD0LE_1RA---_1LC1RE_1RG0RG_0RA0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E F B [0] [0] [1] [0] [1;0;0;0] [1;0;1;1] [1;1;0;1] [1;0;1;1] [1;0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_19362_07 : ~halts (TM_from_str "1RB1LB_0RC0LG_1RD1LA_1RE0RD_1LF0RC_0LB0LC_---1LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C D [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_19362_08 : ~halts (TM_from_str "1RB1LB_0RC0LG_1RD1LA_1RE0RD_1LF0RC_1RD0LC_---1LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D E [1] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_19362_09 : ~halts (TM_from_str "1RB1LB_0RC0LG_1RD1LE_0RE0LF_1LF---_1LC1RA_0LA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0RG_1LD1RE_0LE0RF_1RF---_1RC1LA_0RA0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F A [1] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19362_10 : ~halts (TM_from_str "1RB1LB_0RC0LG_1RD1LE_0RE1RA_1LF0RF_0LC0LB_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0RG_1LD1RE_0LE1LA_1RF0LF_0RC0RB_---0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19362_11 : ~halts (TM_from_str "1RB1LB_0RC0RA_1LD1LE_1LE1LF_1RB0RF_---0LG_0LC1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0LA_1RD1RE_1RE1RF_1LB0LF_---0RG_0RC1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C E F [0] [1] [1;0;1] [1] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19362_12 : ~halts (TM_from_str "1RB1LB_0RC0RA_1LD1RA_0LE0LD_0LA0LF_1LG1LC_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0LA_1RD1LA_0RE0RD_0RA0RF_1RG1RC_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C E D [0] [0] [1;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;1;0;1;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19362_13 : ~halts (TM_from_str "1RB1LB_0RC0RA_1LD1RA_0LE0LD_0LA0LF_1LG1LC_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0LA_1RD1LA_0RE0RD_0RA0RF_1RG1RC_1LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C E D [0] [0] [1;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;1;0;1;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19362_14 : ~halts (TM_from_str "1RB1LB_0RC0RA_1LD1RA_0LE0LD_0LA0LF_1LG1LC_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0LC0LA_1RD1LA_0RE0RD_0RA0RF_1RG1RC_1LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C E D [0] [0] [1;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;1;0;1;1;0] [1] [1;1;0;0] 15000%N. Qed.
