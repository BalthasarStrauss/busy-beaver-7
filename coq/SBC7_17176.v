(* SBC7_17176.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17176) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17176_00 : ~halts (TM_from_str "1RB1RF_1LB1LC_0LD0RE_1RE0LE_0RA0LC_---0RG_1RD1RE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D A G [0] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_17176_01 : ~halts (TM_from_str "1RB1RF_1LB1LC_0LD1LD_1LE1RG_1RF0LC_0LF0RA_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RB1RC_0RD1RD_1RE1LG_1LF0RC_0RF0LA_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C D [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17176_02 : ~halts (TM_from_str "1RB1RF_1LB1LC_1LD0LG_1LE0RE_0RA0LC_1RG0LF_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RB1RC_1RD0RG_1RE0LE_0LA0RC_1LG0RF_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A D C [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17176_03 : ~halts (TM_from_str "1RB1RF_1LB1RC_0RA0LD_0LE1LD_1RC0LC_0RG---_1RE0RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E A G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=1101 d1=0101 d1a=01 *)
Lemma sbc7_17176_04 : ~halts (TM_from_str "1RB1RF_1LB1RC_0RD0RB_1LE1RA_0LA0LG_0LE---_0RD0LC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat G C A [0] [1] [0;1] [1] [1;1;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17176_05 : ~halts (TM_from_str "1RB1RF_1LB1RC_0RD1RD_0RE0RC_0RF0LF_1LG---_1LD0LA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A D C [0] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=101110 d1=101101 d1a=- *)
Lemma sbc7_17176_06 : ~halts (TM_from_str "1RB1RF_1LB1RC_1RF0LD_---0LE_1LA1LG_0RA0RB_0LD1LC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E A F [0] [0] [0;1;0] [0] [1;0;1;1;1;0] [1;0;1;1;0;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=101110 d1=101101 d1a=- *)
Lemma sbc7_17176_07 : ~halts (TM_from_str "1RB1RF_1LB1RC_1RF0LD_---0LE_1LA1LG_0RA0RB_1LB1LC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E A F [0] [0] [0;1;0] [0] [1;0;1;1;1;0] [1;0;1;1;0;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=111010 d1=111011 d1a=- *)
Lemma sbc7_17176_08 : ~halts (TM_from_str "1RB1RF_1LB1RC_1RF1LD_1RA0LE_0LC1LA_0RA0RG_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A B [0] [0] [1;0;0] [0] [1;1;1;0;1;0] [1;1;1;0;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17176_09 : ~halts (TM_from_str "1RB1RF_1LC---_0LE0LD_1LE0RF_1RA1RG_1RD1RC_0RC1LG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G D C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17176_10 : ~halts (TM_from_str "1RB1RF_1LC---_0LE0RD_0RA0LB_1RD0LD_1LA0RG_1RE0RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E A G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17176_11 : ~halts (TM_from_str "1RB1RF_1LC---_0LF0RD_0RE0LE_1LC1RG_1RD1RB_0RC1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F E C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_17176_12 : ~halts (TM_from_str "1RB1RF_1LC---_0RE1LD_0LE1RG_1LF0RD_1RD1RC_0RA0LG") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F G C [1] [1] [0;1;1] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17176_13 : ~halts (TM_from_str "1RB1RF_1LC---_1LC0LD_1RE0RF_1LD1RG_0LC1LE_1RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D G E [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17176_14 : ~halts (TM_from_str "1RB1RF_1LC---_1LG1RD_1LG0RE_1RF0RC_1RD0RG_1RA0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D C [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.
