(* SBC7_14584.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14584) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14584_00 : ~halts (TM_from_str "1RB0RB_1RC1LD_0RD0LA_1LE0LF_0LB1RG_0RB0LE_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC1RD_0LD0RA_1RE0RF_0RB1LG_0LB0RE_---1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14584_01 : ~halts (TM_from_str "1RB0RB_1RC1LD_0RD0LE_1LE0LF_0LB1RG_0RB---_0LA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC1RD_0LD0RE_1RE0RF_0RB1LG_0LB---_0RA0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_14584_02 : ~halts (TM_from_str "1RB0RB_1RC1LD_0RD1RG_0LE0LF_1LB0LC_1LE---_0LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC1RD_0LD1LG_0RE0RF_1RB0RC_1RE---_0RA1LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C C D [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14584_03 : ~halts (TM_from_str "1RB0RB_1RC1LD_1LA0LD_0LE0RG_0RF0LB_0LA1RF_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14584_04 : ~halts (TM_from_str "1RB0RB_1RC1LD_1LA0LG_0LE---_0RF0LB_0LA1RF_1RE0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14584_05 : ~halts (TM_from_str "1RB0RB_1RC1LD_1LB0RG_0LA0LE_1LF---_1RA0LG_0RA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14584_06 : ~halts (TM_from_str "1RB0RB_1RC1LE_0RD---_1LA1RF_1RE0LF_0RG1LA_0LB0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_14584_07 : ~halts (TM_from_str "1RB0RB_1RC1LE_0RD0LA_0RE0LC_1LF1LB_0LG---_0LB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC1RE_0LD0RA_0LE0RC_1RF1RB_0RG---_0RB0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E G F [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_14584_08 : ~halts (TM_from_str "1RB0RB_1RC1LE_0RD0LA_0RE0LF_1LF1LB_0LG---_0LB1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC1RE_0LD0RA_0LE0RF_1RF1RB_0RG---_0RB1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C F E [1] [1] [0;0;1] [1] [0;1;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_14584_09 : ~halts (TM_from_str "1RB0RB_1RC1LE_0RD0LA_0RE1LB_1LF1LB_0LG---_0LB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC1RE_0LD0RA_0LE1RB_1RF1RB_0RG---_0RB0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E G F [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14584_10 : ~halts (TM_from_str "1RB0RB_1RC1LE_0RD0RA_1RE0LF_0LD1RG_1LG---_1RA1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B A [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_14584_11 : ~halts (TM_from_str "1RB0RB_1RC1LF_0LD0RE_1LB0LC_0RF---_1LG1RA_0LD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC1RF_0RD0LE_1RB0RC_0LF---_1RG1LA_0RD0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F D G [0] [0] [0;1;0] [0] [0;0;1;1;1;0] [1;0;1;1;1;0] [0;1;0;0;1;0] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14584_12 : ~halts (TM_from_str "1RB0RB_1RC1LF_0RD0LA_1LE1LB_0LB---_0LG1LB_0RD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC1RF_0LD0RA_1RE1RB_0RB---_0RG1RB_0LD0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F E [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14584_13 : ~halts (TM_from_str "1RB0RB_1RC1LF_0RD0LA_1LE1RC_0LB---_0LG0RA_0RD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC1RF_0LD0RA_1RE1LC_0RB---_0RG0LA_0LD0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14584_14 : ~halts (TM_from_str "1RB0RB_1RC1LF_0RD0LE_1LE1LB_0LB0RB_0LC1LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC1RF_0LD0RE_1RE1RB_0RB0LB_0RC1RG_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
