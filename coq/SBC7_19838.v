(* SBC7_19838.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19838) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19838_00 : ~halts (TM_from_str "1RB1LE_1RC1RC_1LD0RA_1LE0LD_1LF0LG_1RB0LC_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC1LC_1RD0LA_1RE0RD_1RF0RG_1LB0RC_---0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C D G [1] [0] [1;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19838_01 : ~halts (TM_from_str "1RB1LE_1RC1RC_1LD0RA_1LE0LD_1LF0LG_1RB0LC_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC1LC_1RD0LA_1RE0RD_1RF0RG_1LB0RC_---1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C D G [1] [0] [1;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_19838_02 : ~halts (TM_from_str "1RB1LE_1RC1RC_1LD0RA_1RE0LD_0LA0LF_0RG0LG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC1LC_1RD0LA_1LE0RD_0RA0RF_0LG0RG_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D G [1] [0] [0;1;1] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;1;0;1;1] [0;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19838_03 : ~halts (TM_from_str "1RB1LE_1RC1RC_1LD0RF_1RA0LE_0LD1RC_1RG0RB_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat E C B [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_19838_04 : ~halts (TM_from_str "1RB1LE_1RC1RD_1LD1LE_0RE0LD_1LF0RG_0LA1RB_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC1LD_1RD1RE_0LE0RD_1RF0LG_0RA1LB_---0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1011 d1a=1 *)
Lemma sbc7_19838_05 : ~halts (TM_from_str "1RB1LE_1RC1RE_0RD1RC_1LE0RB_0LF---_0RA1LG_1RG0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [1] [1;0] [1] [0;0;1;1] [1;0;1;1] [1;0;1;0] [1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_19838_06 : ~halts (TM_from_str "1RB1LE_1RC1RE_0RD1RC_1LE0RB_0LF---_1LC1LG_1RG0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D C [0] [0] [1;0] [0] [1;1;0;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1011 d1a=1 *)
Lemma sbc7_19838_07 : ~halts (TM_from_str "1RB1LE_1RC1RE_0RD1RC_1LE0RB_0LF---_1RB1LG_1RG0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [1] [1;0] [1] [0;0;1;1] [1;0;1;1] [1;0;1;0] [1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_19838_08 : ~halts (TM_from_str "1RB1LE_1RC1RE_1RD1RC_1LE0RB_1LB0LF_---1LG_1RG0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19838_09 : ~halts (TM_from_str "1RB1LE_1RC1RF_0LD---_1RA1LD_0RB0LD_0RA0RG_0LC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=011 d1=010 d1a=- *)
Lemma sbc7_19838_10 : ~halts (TM_from_str "1RB1LE_1RC1RF_0LD0LA_1LA0LA_1LD0RB_1RE0RG_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [1] [1] [1] [1] [0;1;1] [0;1;0] [1;1;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=110 d1a=11 *)
Lemma sbc7_19838_11 : ~halts (TM_from_str "1RB1LE_1RC1RF_0LD0LC_0RD1LA_1LD0RC_1RA0RG_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G F [1] [0] [1] [0] [1;0;0] [1;1;0] [1;1;1] [1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19838_12 : ~halts (TM_from_str "1RB1LE_1RC1RF_0LD0RA_1RA1LD_---0LD_0RB0RG_0LC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D G F [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=010 d1=011 d1a=- *)
Lemma sbc7_19838_13 : ~halts (TM_from_str "1RB1LE_1RC1RF_0LD0RD_0RB1LA_1LD0RG_1RA1RG_---0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B G [1] [0] [1] [0] [0;1;0] [0;1;1] [1;1;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_19838_14 : ~halts (TM_from_str "1RB1LE_1RC1RF_0LD1RA_---1LE_0LF0LA_1RG0RG_1LC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C G [0] [1] [1;0] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1] [1;1;1;1;1] 15000%N. Qed.
