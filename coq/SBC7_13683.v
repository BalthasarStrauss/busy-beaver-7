(* SBC7_13683.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13683) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_13683_00 : ~halts (TM_from_str "1RB0LD_0RC1RE_1LD0RF_1LA1RG_1LC0RA_---0LC_0RB0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13683_01 : ~halts (TM_from_str "1RB0LD_0RC1RE_1LD0RG_1RA1RE_0RF0LE_1LC1RB_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F C [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13683_02 : ~halts (TM_from_str "1RB0LD_0RC1RE_1LD1LC_0LE1RB_1LG1LF_0LA0RF_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1LE_1RD1RC_0RE1LB_1RG1RF_0RA0LF_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat F F D [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13683_03 : ~halts (TM_from_str "1RB0LD_0RC1RE_1LD1RB_0LE---_1LG1LF_0LA0RC_1LF1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1LE_1RD1LB_0RE---_1RG1RF_0RA0LC_1RF1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C E A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13683_04 : ~halts (TM_from_str "1RB0LD_0RC1RE_1LD1RB_0LE---_1LG1LF_0LA0RG_1LF1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1LE_1RD1LB_0RE---_1RG1RF_0RA0LG_1RF1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C E A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13683_05 : ~halts (TM_from_str "1RB0LD_0RC1RE_1LD1RB_1LB1LG_0RF1LC_1LC---_0LD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1LE_1RD1LB_1RB1RG_0LF1RC_1RC---_0RD0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E G D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13683_06 : ~halts (TM_from_str "1RB0LD_0RC1RE_1LD1RB_1RB1LG_0RF1LC_1LC---_0LD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1LE_1RD1LB_1LB1RG_0LF1RC_1RC---_0RD0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E G D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_13683_07 : ~halts (TM_from_str "1RB0LD_0RC1RE_1LD1RC_1LE0RF_---1LF_0LG0LA_1LB1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1LE_1RD1LC_1RE0LF_---1RF_0RG0RA_1RB1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C A B [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=1011 d1=1111 d1a=1111 *)
Lemma sbc7_13683_08 : ~halts (TM_from_str "1RB0LD_0RC1RE_1LD1RD_0LE1LB_1RF1LA_1RA1RG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D F B [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1;1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_13683_09 : ~halts (TM_from_str "1RB0LD_0RC1RE_1LD1RG_1LB1LF_---1LD_0LC0LA_0LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1LE_1RD1LG_1RB1RF_---1RD_0RC0RA_0RE0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [1] [0;1] [1] [0;1;1;1] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_13683_10 : ~halts (TM_from_str "1RB0LD_0RC1RE_1LD1RG_1LB1LF_1LD0LB_0LE0LA_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1LE_1RD1LG_1RB1RF_1RD0RB_0RE0RA_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B F [1] [0] [0;1] [0] [0;1;1;1] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13683_11 : ~halts (TM_from_str "1RB0LD_0RC1RE_1RD---_1LA1RD_1LB1RF_0RA0RG_1RF0RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13683_12 : ~halts (TM_from_str "1RB0LD_0RC1RE_1RD---_1LA1RD_1RF0LF_0RA0RG_1RF1RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13683_13 : ~halts (TM_from_str "1RB0LD_0RC1RE_1RD---_1LA1RD_1RF0LG_0RA0RE_0RG1RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13683_14 : ~halts (TM_from_str "1RB0LD_0RC1RE_1RD---_1LA1RD_1RF0RF_0RA0LG_0RE1RG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.
