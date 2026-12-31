(* SBC7_15235.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15235) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15235_00 : ~halts (TM_from_str "1RB0RG_1RC1LD_1RD0LD_0RE1LF_1LF1RC_0LC0RA_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15235_01 : ~halts (TM_from_str "1RB0RG_1RC1LD_1RD0LF_1RE0RD_1LC0RA_1LC0LF_1LF---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F E B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15235_02 : ~halts (TM_from_str "1RB0RG_1RC1LD_1RD0LF_1RE0RD_1LF0RA_1LC0LF_1LF---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F E B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15235_03 : ~halts (TM_from_str "1RB0RG_1RC1LD_1RD0LF_1RE0RD_1LF0RA_1LC0LF_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C D A [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15235_04 : ~halts (TM_from_str "1RB0RG_1RC1LD_1RD0LF_1RE0RD_1LF0RA_1LC0LF_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C D A [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=010 d1=011 d1a=- *)
Lemma sbc7_15235_05 : ~halts (TM_from_str "1RB0RG_1RC1LD_1RD1RA_1LE0RF_0RC1LB_---0LD_0LA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C G [1] [0] [1] [0] [0;1;0] [0;1;1] [1;1;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_15235_06 : ~halts (TM_from_str "1RB0RG_1RC1LE_0LC0RD_1RE1LE_0LF0RA_1LD0LF_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC1RE_0RC0LD_1LE1RE_0RF0LA_1RD0RF_---0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F D [1] [0] [1;0] [0] [1;1;0;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15235_07 : ~halts (TM_from_str "1RB0RG_1RC1LE_0RD---_1LE1RF_0LB0LC_0RA0RA_0RD0LA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15235_08 : ~halts (TM_from_str "1RB0RG_1RC1LE_0RD---_1LE1RF_0LB0LC_1LD0RA_0RD0LA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15235_09 : ~halts (TM_from_str "1RB0RG_1RC1LE_0RD1LA_1RE0LF_0LB1RF_0RA0LB_---0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=001111 d1=010111 d1a=- *)
Lemma sbc7_15235_10 : ~halts (TM_from_str "1RB0RG_1RC1LE_1LD---_0LG0LB_0RF1RE_1LG0LC_1RA0RG") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E A F [1] [1] [0;1;0] [1] [0;0;1;1;1;1] [0;1;0;1;1;1] [0;1;0;0;1;0] (@nil Sym) [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15235_11 : ~halts (TM_from_str "1RB0RG_1RC1LE_1LD0RA_1RD0RB_0LF0RD_1LD0LC_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15235_12 : ~halts (TM_from_str "1RB0RG_1RC1LE_1LD0RA_1RD0RB_0LF0RD_1LD0LF_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=101111 d1=111111 d1a=- *)
Lemma sbc7_15235_13 : ~halts (TM_from_str "1RB0RG_1RC1LE_1LD1LB_0RF1LC_0LB0LG_---0RA_1RD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC1RE_1RD1RB_0LF1RC_0RB0RG_---0LA_1LD0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A B E [0] [0] [0;1;0] [0] [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15235_14 : ~halts (TM_from_str "1RB0RG_1RC1LE_1RD0RA_1LB1LG_0LF0LB_1LD---_0RC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC1RE_1LD0LA_1RB1RG_0RF0RB_1RD---_0LC0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D E B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.
