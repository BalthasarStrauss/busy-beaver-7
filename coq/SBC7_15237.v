(* SBC7_15237.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15237) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15237_00 : ~halts (TM_from_str "1RB0RG_1RC1LF_1RD---_0RE0RA_0LF0LF_0LA1RG_1LE1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=011110 d1=011010 d1a=- *)
Lemma sbc7_15237_01 : ~halts (TM_from_str "1RB0RG_1RC1LF_1RD0RA_0LE---_1LF1LE_1RB0LG_1RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC1RF_1LD0LA_0RE---_1RF1RE_1LB0RG_1LB0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B C E [1] [0] [0;0;1] [0] [0;1;1;1;1;0] [0;1;1;0;1;0] [0;1;1;0;1;1] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15237_02 : ~halts (TM_from_str "1RB0RG_1RC1LG_0LD1RF_1LB0RE_0RC0LD_1LA---_0RE1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G D C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15237_03 : ~halts (TM_from_str "1RB0RG_1RC1LG_0LD1RF_1LB0RE_0RC0LE_1LA---_0RE1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B F E [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010 d1=110 d1a=1 *)
Lemma sbc7_15237_04 : ~halts (TM_from_str "1RB0RG_1RC1LG_1RD0LE_1LC0RF_1LC0LE_1RA---_1LA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C F G [1] [0] [0] [0] [0;1;0] [1;1;0] [0;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=101 d1=100 d1a=- *)
Lemma sbc7_15237_05 : ~halts (TM_from_str "1RB0RG_1RC1RA_0RD1LF_1LE0RA_1LF0RB_1LA1LD_---0LD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F B G [1] [1] [1] [1] [1;0;1] [1;0;0] [1;1;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=111110 d1=111111 d1a=- *)
Lemma sbc7_15237_06 : ~halts (TM_from_str "1RB0RG_1RC1RA_1LD1RG_---0LE_1RA0LF_1LA1LD_0RA0LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F A B [0] [0] [0;1;0] [0] [1;1;1;1;1;0] [1;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=111110 d1=111111 d1a=- *)
Lemma sbc7_15237_07 : ~halts (TM_from_str "1RB0RG_1RC1RA_1LD1RG_---0LE_1RA0LF_1LA1RF_0RA0LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F A B [0] [0] [0;1;0] [0] [1;1;1;1;1;0] [1;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_15237_08 : ~halts (TM_from_str "1RB0RG_1RC1RB_1LD---_1RF0LE_1LF0LB_1LG0RF_0RA1RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F F D [1] [0] [0;1] [0] [1;1;0;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_15237_09 : ~halts (TM_from_str "1RB0RG_1RC1RB_1LD0RA_0LE1LE_1RB1RF_1RF0LA_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [1] [1] [0;1] [1] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_15237_10 : ~halts (TM_from_str "1RB0RG_1RC1RB_1LD0RA_0RF0LE_---1LF_0RG1LA_0LA0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A B [1] [0] [0;1] [0] [1;1;1;0] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_15237_11 : ~halts (TM_from_str "1RB0RG_1RC1RB_1LD0RA_0RF0LE_---1LF_1RF1LA_0LA0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A B [1] [0] [0;1] [0] [1;1;1;0] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_15237_12 : ~halts (TM_from_str "1RB0RG_1RC1RB_1LD0RA_1RB0LE_---1LF_0RG1LA_0LA0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A B [1] [0] [0;1] [0] [1;1;1;0] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_15237_13 : ~halts (TM_from_str "1RB0RG_1RC1RC_0LD---_1LE0LE_1RG1LF_0LG0LE_0RD1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D G [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_15237_14 : ~halts (TM_from_str "1RB0RG_1RC1RC_0LD---_1LF0LE_1RG1LD_1RF1RA_0RD0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D D G [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.
