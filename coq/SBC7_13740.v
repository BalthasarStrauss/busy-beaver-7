(* SBC7_13740.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13740) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_13740_00 : ~halts (TM_from_str "1RB0LD_1LC1RE_1RD0RA_0RE0LG_0RF---_1LB1RA_0RF1LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F B [1] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=1111 *)
Lemma sbc7_13740_01 : ~halts (TM_from_str "1RB0LD_1LC1RE_1RD1RD_1RF0LB_0RF---_1LG1RA_0LA0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E A [0] [1] [0;1] [1] [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=- *)
Lemma sbc7_13740_02 : ~halts (TM_from_str "1RB0LD_1LC1RE_1RE1RD_1RF0LB_0RF---_1LG1RA_0LA0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E A [0] [1] [0;1] [1] [1;1;0;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_13740_03 : ~halts (TM_from_str "1RB0LD_1LC1RE_1RF1LD_1LE---_0LF0LG_0LB0RG_0RA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1LE_1LF1RD_1RE---_0RF0RG_0RB0LG_0LA0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E C F [1] [1] [1;0;0] [1] [0;0;1;0;1;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13740_04 : ~halts (TM_from_str "1RB0LD_1LC1RE_1RG1LD_1LA1LF_0LF1RE_0LB0RA_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1LE_1LG1RD_1RA1RF_0RF1LE_0RB0LA_---0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E A F [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=101 d1a=- *)
Lemma sbc7_13740_05 : ~halts (TM_from_str "1RB0LD_1LC1RF_---1LD_1LE0RA_1LA0LB_0LC1RG_1RB1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1LF_---1RD_1RE0LA_1RA0RB_0RC1LG_1LB1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F B D [1] [0] [1;1] [0] [1;0;0] [1;0;1] [1;1;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=101 d1a=- *)
Lemma sbc7_13740_06 : ~halts (TM_from_str "1RB0LD_1LC1RF_---1LD_1LE0RA_1LA0LC_1LG1RG_1RB1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1LF_---1RD_1RE0LA_1RA0RC_1RG1LG_1LB1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C D [1] [0] [1;1] [0] [1;0;0] [1;0;1] [1;1;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=00111 d1=11111 d1a=11 *)
Lemma sbc7_13740_07 : ~halts (TM_from_str "1RB0LD_1LC1RF_0LE0RD_---0RB_1RA1LE_0RB1RG_0LD1RC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E F C [1] [1] [1;1;1] [1] [0;0;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13740_08 : ~halts (TM_from_str "1RB0LD_1LC1RF_0LE0RD_0RB0LD_1RD0LA_0RC0RG_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13740_09 : ~halts (TM_from_str "1RB0LD_1LC1RF_0LE0RD_0RB0LD_1RD0LA_0RC1RG_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13740_10 : ~halts (TM_from_str "1RB0LD_1LC1RF_0LE0RD_0RB0LD_1RD1RG_0RC1RG_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13740_11 : ~halts (TM_from_str "1RB0LD_1LC1RF_0LE0RD_0RB1LC_1RD0LA_0RC0RG_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13740_12 : ~halts (TM_from_str "1RB0LD_1LC1RF_0LE0RD_0RB1LC_1RD1RG_0RC1RG_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_13740_13 : ~halts (TM_from_str "1RB0LD_1LC1RF_0LF0RA_0LE0RE_0RB1RE_1RD0RG_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B D [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_13740_14 : ~halts (TM_from_str "1RB0LD_1LC1RF_0LF0RA_0LE0RG_0RB1RE_1RD1LC_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B D [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
