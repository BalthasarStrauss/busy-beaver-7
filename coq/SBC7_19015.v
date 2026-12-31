(* SBC7_19015.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19015) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19015_00 : ~halts (TM_from_str "1RB0RE_0RC1LF_1LD1RA_0LA0RB_0LF---_0LG0RD_0RC1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19015_01 : ~halts (TM_from_str "1RB0RE_0RC1LF_1LD1RA_0LA0RG_0LF---_0LG0RD_0RC1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_19015_02 : ~halts (TM_from_str "1RB0RE_0RC1LF_1LD1RF_0LE0LG_1RB1LC_0RC0LA_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC1RF_1RD1LF_0RE0RG_1LB1RC_0LC0RA_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19015_03 : ~halts (TM_from_str "1RB0RE_0RC1LG_1LD1RA_0LA---_0LF---_0LB0RB_0LA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19015_04 : ~halts (TM_from_str "1RB0RE_0RC1LG_1LD1RA_0LA---_0LF1RE_0LB0RB_0LA1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19015_05 : ~halts (TM_from_str "1RB0RE_0RC1LG_1LD1RA_0LA0RB_0LF---_0LB---_0LA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19015_06 : ~halts (TM_from_str "1RB0RE_0RC1LG_1LD1RA_0LA0RB_0LF---_0LB0RE_0LF0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19015_07 : ~halts (TM_from_str "1RB0RE_0RC1LG_1LD1RA_0LA1RE_0LF---_0LB0RB_0LA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_19015_08 : ~halts (TM_from_str "1RB0RE_0RC1LG_1LD1RF_0LE0LB_1RB1LC_0RC0LA_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC1RG_1RD1LF_0RE0RB_1LB1RC_0LC0RA_---0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=111101 d1=111111 d1a=111 *)
Lemma sbc7_19015_09 : ~halts (TM_from_str "1RB0RE_0RC1RA_1LD1RC_1LB0LF_1RG1LB_1LD1LA_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F A F [0] [1] [1;0;1] [1] [1;1;1;1;0;1] [1;1;1;1;1;1] [1;0;1;1;0;1] [1;1;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=1111 d1=0111 d1a=- *)
Lemma sbc7_19015_10 : ~halts (TM_from_str "1RB0RE_0RC1RA_1RD0LF_1LE0RA_1LA0LF_0LG1LG_---0LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D B A [0] [1] [0] [1] [1;1;1;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=1 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19015_11 : ~halts (TM_from_str "1RB0RE_0RC1RB_0RD0RA_1LE1RG_1LF0LD_1LA1LC_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 1%nat F B C [1] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19015_12 : ~halts (TM_from_str "1RB0RE_0RC1RB_1LC1LD_0LA0LF_1RB1LD_1LE0LG_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC1LB_1RC1RD_0RA0RF_1LB1RD_1RE0RG_---1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19015_13 : ~halts (TM_from_str "1RB0RE_0RC1RB_1LC1LD_0LA0LG_1LF1LD_0RB---_1LE0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC1LB_1RC1RD_0RA0RG_1RF1RD_0LB---_1RE0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19015_14 : ~halts (TM_from_str "1RB0RE_0RC1RB_1LC1LD_0LA0LG_1RF1LD_---1RB_1LE0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC1LB_1RC1RD_0RA0RG_1LF1RD_---1LB_1RE0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.
