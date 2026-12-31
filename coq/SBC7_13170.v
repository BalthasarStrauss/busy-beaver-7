(* SBC7_13170.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13170) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13170_00 : ~halts (TM_from_str "1RB0LA_0LC0RE_1RE1LD_0LC0RA_0RF---_1LD1RG_0RB0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G E [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13170_01 : ~halts (TM_from_str "1RB0LA_0LC0RG_1RD0RD_1LE1RF_0LF1RC_0RB0LA_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_13170_02 : ~halts (TM_from_str "1RB0LA_0LC1RD_---0LD_0LE1LF_1RA1LB_1LA0RG_0RE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC1LD_---0RD_0RE1RF_1LA1RB_1RA0LG_0LE1LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A A F [1] [0] [0;1] [0] [1;1;0;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13170_03 : ~halts (TM_from_str "1RB0LA_0LC1RE_1LA1RD_0RB1LA_0RF---_1LG0RD_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_13170_04 : ~halts (TM_from_str "1RB0LA_0RC---_0RD0RA_1LD1LE_0LF1LE_1RB0LG_1LE1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC---_0LD0LA_1RD1RE_0RF1RE_1LB0RG_1RE1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E G [0] [1] [0;1] [1] [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_13170_05 : ~halts (TM_from_str "1RB0LA_0RC---_1LD1RE_0LE0RA_1RG0LF_0RC1LD_1LD0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F E B [0] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13170_06 : ~halts (TM_from_str "1RB0LA_0RC---_1LD1RG_1LE0RB_0RA1RF_0RC0LF_0RD1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C D [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13170_07 : ~halts (TM_from_str "1RB0LA_0RC---_1LD1RG_1LE0RB_0RA1RF_0RC0LF_0RD1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C D [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13170_08 : ~halts (TM_from_str "1RB0LA_0RC---_1LD1RG_1LE0RB_0RA1RF_0RC0LF_0RD1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C D [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13170_09 : ~halts (TM_from_str "1RB0LA_0RC0LB_1LD1RF_1LE---_0RA1RB_0RG0RD_0LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C G [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13170_10 : ~halts (TM_from_str "1RB0LA_0RC0LB_1LD1RF_1LE0RB_0RA1RB_0RD0RG_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C D [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13170_11 : ~halts (TM_from_str "1RB0LA_0RC0LB_1LD1RF_1LE0RB_0RA1RB_0RD0RG_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C D [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=1 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_13170_12 : ~halts (TM_from_str "1RB0LA_0RC0LD_1LA---_1RE1LD_1RG1RF_0RB0RE_1RC1RE") c0.
Proof. solve_sbc7b_vm 5000%N 1%nat D F E [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13170_13 : ~halts (TM_from_str "1RB0LA_0RC0LF_1LD1RG_1LE0RB_0RA0RB_1LD---_0RD1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C D [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=011010 d1=010010 d1a=- *)
Lemma sbc7_13170_14 : ~halts (TM_from_str "1RB0LA_0RC0RA_1RD0LE_1LC0LB_1LF---_1LC1LG_1LB0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B D B [1] [1] [1;1;0] [1] [0;1;1;0;1;0] [0;1;0;0;1;0] [1;1;0;1;1;0] (@nil Sym) [1;0;1;0] 15000%N. Qed.
