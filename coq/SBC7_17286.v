(* SBC7_17286.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17286) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17286_00 : ~halts (TM_from_str "1RB1RG_0RC1LG_0LD0RE_1RE1LA_0RF---_1LA1RG_0RC0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17286_01 : ~halts (TM_from_str "1RB1RG_0RC1LG_0LD1RA_0RE0RB_1LF0LB_0LA---_0LE0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A B [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17286_02 : ~halts (TM_from_str "1RB1RG_0RC1LG_0LD1RA_1RE0LD_1LF0RB_---0LA_0LD0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17286_03 : ~halts (TM_from_str "1RB1RG_0RC1LG_1LD0LE_0LE0RA_1RG1LF_0LA---_0LD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC1RG_1RD0RE_0RE0LA_1LG1RF_0RA---_0RD0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=011100 d1=011101 d1a=01 *)
Lemma sbc7_17286_04 : ~halts (TM_from_str "1RB1RG_0RC1LG_1LD0RA_0LE---_1LF0LD_1RG1LC_0RB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC1RG_1RD0LA_0RE---_1RF0RD_1LG1RC_0LB0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A D C [0] [0] [0;0;1] [0] [0;1;1;1;0;0] [0;1;1;1;0;1] [0;0;1;0;0;1] [0;1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17286_05 : ~halts (TM_from_str "1RB1RG_0RC1LG_1LD1RA_1RE0LB_0RC1LF_---0RB_0LD0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17286_06 : ~halts (TM_from_str "1RB1RG_0RC1LG_1LD1RF_0LE0RB_1RB1LC_0RD1LA_---0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=001111 d1=001101 d1a=- *)
Lemma sbc7_17286_07 : ~halts (TM_from_str "1RB1RG_0RC1RA_1LD0RE_0LE1RE_1RA0LF_0RE1LC_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C A G [1] [1] [0;1;0] [1] [0;0;1;1;1;1] [0;0;1;1;0;1] [0;1;0;0;1;1] (@nil Sym) [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17286_08 : ~halts (TM_from_str "1RB1RG_0RC1RB_1LC1LD_0LE0LF_1LA0RA_1LD1LE_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC1LB_1RC1RD_0RE0RF_1RA0LA_1RD1RE_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B D E [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17286_09 : ~halts (TM_from_str "1RB1RG_0RC1RB_1LC1LD_0LE0LF_1LA0RA_1RG0LA_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC1LB_1RC1RD_0RE0RF_1RA0LA_1LG0RA_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B D A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17286_10 : ~halts (TM_from_str "1RB1RG_0RC1RB_1LC1LD_1LE0LF_0LA0RB_1LD1LA_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC1LB_1RC1RD_1RE0RF_0RA0LB_1RD1RA_---0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B D A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_17286_11 : ~halts (TM_from_str "1RB1RG_0RC1RB_1LD0RA_0LE---_1LF1LE_0RC0LC_0LF0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [1;1;0;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=0111 d1a=011 *)
Lemma sbc7_17286_12 : ~halts (TM_from_str "1RB1RG_0RC1RB_1LD0RA_0LE0LE_1RG0LF_0LB0LB_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B A [0] [1] [0;1] [1] [1;0;0;1] [0;1;1;1] [0;1;0;1] [0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_17286_13 : ~halts (TM_from_str "1RB1RG_0RC1RB_1LD0RA_0LE0RC_0LF0LD_1RF1RB_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [0;1] [1] [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_17286_14 : ~halts (TM_from_str "1RB1RG_0RC1RB_1LD0RA_0LE0RC_0LF0LD_1RF1RB_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [0;1] [1] [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;0;1] 15000%N. Qed.
