(* SBC7_14190.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14190) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14190_00 : ~halts (TM_from_str "1RB0LF_0RC1RF_0LD0RE_1RE1LC_0RF1LG_1LC0LG_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B E [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14190_01 : ~halts (TM_from_str "1RB0LF_0RC1RF_0LD0RE_1RE1LG_0RF---_1LG1RB_0LD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14190_02 : ~halts (TM_from_str "1RB0LF_0RC1RF_0LD0RE_1RE1RF_0RF1LG_1LC0LG_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14190_03 : ~halts (TM_from_str "1RB0LF_0RC1RF_0LD1RG_1RE0LD_1LA0RB_1RB1RC_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14190_04 : ~halts (TM_from_str "1RB0LF_0RC1RF_1LD0RD_0LE1RB_1RB1LC_0LE1LG_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC1LF_1RD0LD_0RE1LB_1LB1RC_0RE1RG_---0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_14190_05 : ~halts (TM_from_str "1RB0LF_0RC1RF_1LD1RD_0LE0RB_0LG1LA_1RD0RF_---1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C D [0] [0] [1;0] [0] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14190_06 : ~halts (TM_from_str "1RB0LF_0RC1RF_1RD---_1LE1RG_0LA0LE_0RG0LB_0LB0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C G [0] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_14190_07 : ~halts (TM_from_str "1RB0LF_0RC1RF_1RD0LD_0LE0RF_1LA1RE_1RC0RG_1LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14190_08 : ~halts (TM_from_str "1RB0LF_0RC1RG_0RD0RG_1RE0LC_0LA---_1LA1RF_1RC1RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F C D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_14190_09 : ~halts (TM_from_str "1RB0LF_0RC1RG_0RD1LF_0LE---_1LF0RB_1LA1RE_0LC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B C [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_14190_10 : ~halts (TM_from_str "1RB0LF_0RC1RG_1LD---_0LE1RA_1RF0LF_0LD0RC_0RF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B G [0] [1] [1;0] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1] [1;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_14190_11 : ~halts (TM_from_str "1RB0LF_0RC1RG_1LD0LG_0LE0RF_0RA1LE_1LD0RA_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A G [1] [0] [0;1] [0] [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14190_12 : ~halts (TM_from_str "1RB0LF_0RC1RG_1LD0RD_0LE1LF_1RB1LC_0RA0LD_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC1LG_1RD0LD_0RE1RF_1LB1RC_0LA0RD_---1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14190_13 : ~halts (TM_from_str "1RB0LF_0RC1RG_1LD0RE_1RE0LD_0RF1RC_0LC1RB_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_14190_14 : ~halts (TM_from_str "1RB0LF_0RC1RG_1LD0RG_0LE0LC_0RA0LF_1LD1RE_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D A G [1] [0] [0;0] [0] [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.
