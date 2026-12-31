(* SBC7_19641.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19641) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19641_00 : ~halts (TM_from_str "1RB1LD_1RC1RG_0LD---_0RE1LD_0RA0LF_1LA0RG_1RF1RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F E [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_19641_01 : ~halts (TM_from_str "1RB1LD_1RC1RG_0LD0RA_0RF1RE_1LF0LC_1RC0LE_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19641_02 : ~halts (TM_from_str "1RB1LD_1RC1RG_1LA---_0RE1LD_0RA0LF_1LA0RG_1RF1RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F E [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19641_03 : ~halts (TM_from_str "1RB1LD_1RC1RG_1LD---_0RE1LD_0RA0LF_1LA0RG_1RF1RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D G F [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_19641_04 : ~halts (TM_from_str "1RB1LD_1RC1RG_1LD0RB_1RE0LD_1RF0LA_0RE1LE_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D E F [0] [0] [0] [0] [1;0] [1;1] [0;0] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19641_05 : ~halts (TM_from_str "1RB1LE_0LB0RC_0RD1RG_1LE1RF_0LF0RB_1RC0LC_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19641_06 : ~halts (TM_from_str "1RB1LE_0LB0RC_1RD0LG_1LE1RB_0RC0LF_1LA1LC_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RB0LC_1LD0RG_1RE1LB_0LC0RF_1RA1RC_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19641_07 : ~halts (TM_from_str "1RB1LE_0LB0RC_1RD1LA_1LA0RC_1LF0LG_0LD0LE_---1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RB0LC_1LD1RA_1RA0LC_1RF0RG_0RD0RE_---1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19641_08 : ~halts (TM_from_str "1RB1LE_0LB0RC_1RD1LA_1LA0RC_1LF1LG_0LD0LE_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RB0LC_1LD1RA_1RA0LC_1RF1RG_0RD0RE_---0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_19641_09 : ~halts (TM_from_str "1RB1LE_0LB0RC_1RD1LC_0RE0RC_0LF0LG_1LA0LD_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RB0LC_1LD1RC_0LE0LC_0RF0RG_1RA0RD_1RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D D E [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_19641_10 : ~halts (TM_from_str "1RB1LE_0LB0RC_1RD1LC_0RE1RB_0LF0LG_1LA0LD_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RB0LC_1LD1RC_0LE1LB_0RF0RG_1RA0RD_1RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D D E [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19641_11 : ~halts (TM_from_str "1RB1LE_0LB0RC_1RD1LC_1LA0RC_1LF0LG_0LD0LE_---1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RB0LC_1LD1RC_1RA0LC_1RF0RG_0RD0RE_---1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19641_12 : ~halts (TM_from_str "1RB1LE_0LB0RC_1RD1LC_1LA0RC_1LF1LG_0LD0LE_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RB0LC_1LD1RC_1RA0LC_1RF1RG_0RD0RE_---0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_19641_13 : ~halts (TM_from_str "1RB1LE_0LB0RC_1RD1RB_1LA1RF_1RA0LD_0RE1RG_1LB---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D D B [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_19641_14 : ~halts (TM_from_str "1RB1LE_0LB0RC_1RD1RE_0LA1RE_0LF0RF_1LD1RG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C E [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.
