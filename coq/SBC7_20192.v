(* SBC7_20192.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20192) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_20192_00 : ~halts (TM_from_str "1RB1RD_1RC1RF_1LD1RG_1RB0LE_1LA1LD_1RC---_0RB1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_20192_01 : ~halts (TM_from_str "1RB1RD_1RC1RG_1LA1LE_1LF1LC_0LD1LF_1RG---_1LD0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC1LG_1RA1RE_1RF1RC_0RD1RF_1LG---_1RD0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B A D [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_20192_02 : ~halts (TM_from_str "1RB1RD_1RC1RG_1LC1RA_0LE0LG_1RC0LF_1LE1RF_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G D [0] [1] [1;1] [1] [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=- *)
Lemma sbc7_20192_03 : ~halts (TM_from_str "1RB1RD_1RC1RG_1LD0LF_1LB0LE_---1LC_1LD0RA_0RF1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A G [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_20192_04 : ~halts (TM_from_str "1RB1RD_1RC1RG_1LD1RD_0RB0LE_1LA1LF_1RB0LE_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_20192_05 : ~halts (TM_from_str "1RB1RD_1RC1RG_1LD1RD_0RF0LE_1LA1LD_1RC0RB_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_20192_06 : ~halts (TM_from_str "1RB1RD_1RC1RG_1LD1RD_0RF0LE_1LA1LD_1RC0RG_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_20192_07 : ~halts (TM_from_str "1RB1RD_1RC1RG_1LD1RF_0RF0LE_1LA1LD_0RB1LA_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_20192_08 : ~halts (TM_from_str "1RB1RD_1RC1RG_1RD1RA_0LE0LG_1RC0LF_1LE1RF_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B A [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_20192_09 : ~halts (TM_from_str "1RB1RE_0LB0LC_1LD1RC_0LE0LC_0RF0RG_1RA0RD_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D D E [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20192_10 : ~halts (TM_from_str "1RB1RE_0LB0LC_1LD1RC_1RA0LC_1RF0RG_0RD0RE_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20192_11 : ~halts (TM_from_str "1RB1RE_0LB0LC_1LD1RC_1RA0LC_1RF1RG_0RD0RE_---0LF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_20192_12 : ~halts (TM_from_str "1RB1RE_0LB0LC_1RD1LC_1RA1LB_0RA0RF_1RG0RA_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C F E [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=000101 d1=010101 d1a=01 *)
Lemma sbc7_20192_13 : ~halts (TM_from_str "1RB1RE_0LB0RC_1RD0RA_1LE0LF_1LA0LD_1LG0RG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RB0LC_1LD0LA_1RE0RF_1RA0RD_1RG0LG_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C E A [0] [1] [1;0;0] [1] [0;0;0;1;0;1] [0;1;0;1;0;1] [1;0;0;1;0;0] [0;1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_20192_14 : ~halts (TM_from_str "1RB1RE_0LB1LC_1LD0LB_1RA0RB_---0RF_1RD1RG_1RF0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F G [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.
