(* SBC7_13743.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13743) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13743_00 : ~halts (TM_from_str "1RB0LD_1LC1RG_0RA0LD_1LE---_1RF0LF_0LC0RA_0LF0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1LG_0LA0RD_1RE---_1LF0RF_0RC0LA_0RF0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=110 d1=010 d1a=- *)
Lemma sbc7_13743_01 : ~halts (TM_from_str "1RB0LD_1LC1RG_0RB1RD_1LF1LE_---0RA_1LB1LD_1RA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1LG_0LB1LD_1RF1RE_---0LA_1RB1RD_1LA0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E D [1] [1] [1] [1] [1;1;0] [0;1;0] [1;1;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_13743_02 : ~halts (TM_from_str "1RB0LD_1LC1RG_0RE1RD_0RE0LC_1LF1RA_0LA0RC_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A G [0] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_13743_03 : ~halts (TM_from_str "1RB0LD_1LC1RG_0RE1RD_0RE0LC_1LF1RA_0LA0RD_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A G [0] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13743_04 : ~halts (TM_from_str "1RB0LD_1LC1RG_1LF1RD_---1LE_1LE0LF_0RB0LA_1LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1LG_1RF1LD_---1RE_1RE0RF_0LB0RA_1RA0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat G E A [0] [1] [1;1] [1] [0;0;0;1] [0;1;0;1] [1;1;1;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_13743_05 : ~halts (TM_from_str "1RB0LD_1LC1RG_1RD0RA_0RE0LE_0RF1LE_1LB1RA_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F B [1] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_13743_06 : ~halts (TM_from_str "1RB0LD_1LC1RG_1RF0LD_1LE1RF_0RD1LA_0RA---_1RC1RG") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C B [1] [1] [1;0] [1] [1;1;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_13743_07 : ~halts (TM_from_str "1RB0LD_1RC---_0LA1RG_0LA0LE_0RF1RE_1LC0RG_1RE0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E G [0] [1] [0;1] [1] [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_13743_08 : ~halts (TM_from_str "1RB0LD_1RC---_0LA1RG_0LA0LE_0RF1RE_1LD0RG_1RE0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E G [0] [1] [0;1] [1] [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_13743_09 : ~halts (TM_from_str "1RB0LD_1RC---_0LC1LA_1RE0RF_1LD1RG_0LB1LE_1RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D G E [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_13743_10 : ~halts (TM_from_str "1RB0LD_1RC---_0LD1LE_1RE1LA_1LF1RG_1RE0RC_1RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F G E [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13743_11 : ~halts (TM_from_str "1RB0LD_1RC---_0RD---_1LE1RF_0LF0RA_0RG1RD_0LB0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_13743_12 : ~halts (TM_from_str "1RB0LD_1RC---_0RD0RE_1LE1LF_0LA1RG_1RE0LA_0RB0LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C D [0] [1] [1;0;0] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [1;0;0;1;0;0] [1] [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_13743_13 : ~halts (TM_from_str "1RB0LD_1RC---_0RD0RE_1LE1LF_0LA1RG_1RE0RF_0RB1RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C D [0] [1] [1;0;0] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [1;0;0;1;0;0] [1] [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_13743_14 : ~halts (TM_from_str "1RB0LD_1RC---_0RD0RG_1LE0RF_0LA0RC_1LB1LD_0RF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D B F [0] [1] [0;1;0] [1] [0;0;1;0;1;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [0;0;1;1] 15000%N. Qed.
