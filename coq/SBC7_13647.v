(* SBC7_13647.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13647) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13647_00 : ~halts (TM_from_str "1RB0LD_0RC0LE_0LD1RG_0RE0LB_1LF---_0LA0RB_0RF1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13647_01 : ~halts (TM_from_str "1RB0LD_0RC0LE_0LD1RG_0RE1RF_1LF---_0LA0RB_0RF1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_13647_02 : ~halts (TM_from_str "1RB0LD_0RC0LE_1LC1RA_0RF1RE_0LA0RG_1LE1RA_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B F [0] [1] [1;0] [1] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13647_03 : ~halts (TM_from_str "1RB0LD_0RC0LE_1LD---_1RB0RG_0LF1LE_1RF1RD_1RD1RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E D A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_13647_04 : ~halts (TM_from_str "1RB0LD_0RC0LE_1LD0LA_0RD1RE_1LF0RB_---0LG_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C C B [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13647_05 : ~halts (TM_from_str "1RB0LD_0RC0LE_1LD0RE_1RA1RE_0RF1RG_1LG1RB_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13647_06 : ~halts (TM_from_str "1RB0LD_0RC0LE_1LD0RF_0LE0RF_0RA1LF_0LA0LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0RE_1RD0LF_0RE0LF_0LA1RF_0RA0RG_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13647_07 : ~halts (TM_from_str "1RB0LD_0RC0LE_1LD0RG_1RA1RE_0RF0LE_1LC1RB_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F C [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13647_08 : ~halts (TM_from_str "1RB0LD_0RC0LE_1LD1RG_0RE1LE_1LF1RE_0LA0RB_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G B [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13647_09 : ~halts (TM_from_str "1RB0LD_0RC0LE_1RD---_1LA1RD_1RG1RF_1RE0LG_0RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D G F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13647_10 : ~halts (TM_from_str "1RB0LD_0RC0LE_1RD0LF_1LB1RG_1LC---_0LB0RC_0LF1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0RE_1LD0RF_1RB1LG_1RC---_0RB0LC_0RF1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G C B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=111110 d1=011110 d1a=- *)
Lemma sbc7_13647_11 : ~halts (TM_from_str "1RB0LD_0RC0LE_1RD1RE_1LB1LG_0LF1RA_1LD0RB_---1LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F C B [0] [0] [1;1;0] [0] [1;1;1;1;1;0] [0;1;1;1;1;0] [1;1;0;1;1;0] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_13647_12 : ~halts (TM_from_str "1RB0LD_0RC0LF_0LD---_1LE1RG_1LA0LE_0RD1RF_0LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0RF_0RD---_1RE1LG_1RA0RE_0LD1LF_0RG0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13647_13 : ~halts (TM_from_str "1RB0LD_0RC0LF_0LD1RA_0RE1RF_1LF1RA_0LA0RG_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A D [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13647_14 : ~halts (TM_from_str "1RB0LD_0RC0LF_0LD1RA_1RE0LB_1LE0LA_0RC0RG_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
