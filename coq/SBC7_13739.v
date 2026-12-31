(* SBC7_13739.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13739) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_13739_00 : ~halts (TM_from_str "1RB0LD_1LC1RE_0RF0LD_0LE0LC_1RC0LA_1RB0RG_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E F C [0] [0] [0;1;0] [0] [0;0;1;1;1;0] [1;0;1;1;1;0] [0;1;0;0;1;0] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_13739_01 : ~halts (TM_from_str "1RB0LD_1LC1RE_0RG0LD_0LE0LC_1RF0LA_0RG---_1RB0RC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E G F [0] [0] [0;1;0] [0] [0;0;1;1;1;0] [1;0;1;1;1;0] [0;1;0;0;1;0] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_13739_02 : ~halts (TM_from_str "1RB0LD_1LC1RE_1LA0LD_1LB0RG_1RF1RE_0RG0LD_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C F B [1] [1] [1;0] [1] [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_13739_03 : ~halts (TM_from_str "1RB0LD_1LC1RE_1LA1RC_0LC0LC_1RF---_1RG0LG_0RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G F [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=0 qR=1 d0=100111 d1=111111 d1a=111 *)
Lemma sbc7_13739_04 : ~halts (TM_from_str "1RB0LD_1LC1RE_1LA1RC_0RG0LC_1RF---_0LG0RD_0RD1RA") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat D B F [0] [1] [1;0;1;0] [1] [1;0;0;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=0 qR=1 d0=001111 d1=111111 d1a=11 *)
Lemma sbc7_13739_05 : ~halts (TM_from_str "1RB0LD_1LC1RE_1LA1RC_0RG0LC_1RF---_1RB0RD_0RD1RF") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat C F E [0] [1] [0;1;0;1] [1] [0;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_13739_06 : ~halts (TM_from_str "1RB0LD_1LC1RE_1LE1RD_0RB0RB_0LA1RF_0RC0RG_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A B C [0] [0] [1;1;0] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [1;1;0;1;1;0] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13739_07 : ~halts (TM_from_str "1RB0LD_1LC1RE_1LG1LD_1LA1LF_0LF1RE_0LB0RA_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1LE_1RG1RD_1RA1RF_0RF1LE_0RB0LA_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E A F [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13739_08 : ~halts (TM_from_str "1RB0LD_1LC1RE_1LG1LD_1LA1LF_0LF1RE_0LB0RA_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1LE_1RG1RD_1RA1RF_0RF1LE_0RB0LA_1LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E A F [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_13739_09 : ~halts (TM_from_str "1RB0LD_1LC1RE_1RA1RD_1RF0LB_0RF---_1LG1RA_0LA0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A E [0] [1] [0;1] [1] [0;1;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=- *)
Lemma sbc7_13739_10 : ~halts (TM_from_str "1RB0LD_1LC1RE_1RB1RD_1RF0LB_0RF---_1LG1RA_0LA0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E A [0] [1] [0;1] [1] [1;1;0;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_13739_11 : ~halts (TM_from_str "1RB0LD_1LC1RE_1RC1RD_0RF0LB_1LA0RD_1LA0RG_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E F [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_13739_12 : ~halts (TM_from_str "1RB0LD_1LC1RE_1RC1RD_0RF0LB_1LA0RD_1LA1RG_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E F [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=111 *)
Lemma sbc7_13739_13 : ~halts (TM_from_str "1RB0LD_1LC1RE_1RC1RD_1RF0LB_0RF---_1LG1RA_0LA0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A E [0] [1] [0;1] [1] [0;1;1;1] [1;1;1;1] [0;1;0;1] [1;1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=111 *)
Lemma sbc7_13739_14 : ~halts (TM_from_str "1RB0LD_1LC1RE_1RC1RD_1RF0LB_0RF---_1LG1RA_0LA1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A E [0] [1] [0;1] [1] [0;1;1;1] [1;1;1;1] [0;1;0;1] [1;1;1] [1;1;1] 15000%N. Qed.
