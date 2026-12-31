(* SBC7_17324.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17324) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17324_00 : ~halts (TM_from_str "1RB1RG_1LC1RF_1RE0LD_1LC1RD_---1RA_0RA0RA_1RC0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17324_01 : ~halts (TM_from_str "1RB1RG_1LC1RF_1RE0LD_1LC1RD_---1RA_1LB0RA_0RC0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17324_02 : ~halts (TM_from_str "1RB1RG_1LC1RF_1RE0LD_1LC1RD_---1RA_1LB0RA_1RC0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_17324_03 : ~halts (TM_from_str "1RB1RG_1LC1RF_1RE1LD_1RC0LB_1RB0RA_0RD0RC_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B B E [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=101100 d1=101101 d1a=101 *)
Lemma sbc7_17324_04 : ~halts (TM_from_str "1RB1RG_1LC1RG_---0LD_0LE1LF_1RA0LG_1LE0LC_0RD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1LG_---0RD_0RE1RF_1LA0RG_1RE0RC_0LD0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G C G [1] [0] [1;0;1] [0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1] [0;0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=101011 d1=001011 d1a=- *)
Lemma sbc7_17324_05 : ~halts (TM_from_str "1RB1RG_1LC1RG_0RA1LD_0LE---_1LF1LB_0LG0LB_0RC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1LG_0LA1RD_0RE---_1RF1RB_0RG0RB_0LC0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F C F [0] [1] [1;0;0] [1] [1;0;1;0;1;1] [0;0;1;0;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=101011 d1=001011 d1a=- *)
Lemma sbc7_17324_06 : ~halts (TM_from_str "1RB1RG_1LC1RG_0RB1LD_0LE---_1LF1LB_0RA0LB_0RC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC1LG_0LB1RD_0RE---_1RF1RB_0LA0RB_0LC0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F C F [0] [1] [1;0;0] [1] [1;0;1;0;1;1] [0;0;1;0;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17324_07 : ~halts (TM_from_str "1RB1RG_1RC---_0LD0LD_0LE1LD_1RF1RG_1RA0RE_1RC0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G E [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17324_08 : ~halts (TM_from_str "1RB1RG_1RC---_0LD0LD_1LF0LE_1RC1LD_1RA0RE_0RF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17324_09 : ~halts (TM_from_str "1RB1RG_1RC---_0LD0LD_1RA0RE_0LE1LF_1LD0LB_0RD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat D G A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17324_10 : ~halts (TM_from_str "1RB1RG_1RC---_0LD0LD_1RA0RE_0LE1LF_1LD0LD_1RD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17324_11 : ~halts (TM_from_str "1RB1RG_1RC---_0LD0LD_1RA0RE_0LE1LF_1LD1LB_0RD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat D G A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17324_12 : ~halts (TM_from_str "1RB1RG_1RC---_0LD0LF_1LF0LE_1RC1LD_1RA0RE_0RF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17324_13 : ~halts (TM_from_str "1RB1RG_1RC---_0LD0RE_0LE1LD_1RF1RG_1RA0LB_0RF0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G E [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=110101 d1=101101 d1a=1 *)
Lemma sbc7_17324_14 : ~halts (TM_from_str "1RB1RG_1RC---_0LD0RE_0RA1RE_1LF0LE_0LA1LD_0RF1RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D C F [1] [1] [1;0;0] [1] [1;1;0;1;0;1] [1;0;1;1;0;1] [1;0;0;1;0;0] [1] [0;1;0;1] 15000%N. Qed.
