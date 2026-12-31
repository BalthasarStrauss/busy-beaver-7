(* SBC7_14789.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14789) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14789_00 : ~halts (TM_from_str "1RB0RD_1RC0LG_1LC0LD_1RF1LE_0LB1LD_0RE0LA_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC0RG_1RC0RD_1LF1RE_0RB1RD_0LE0RA_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=110 d1=100 d1a=- *)
Lemma sbc7_14789_01 : ~halts (TM_from_str "1RB0RD_1RC0LG_1LD1RA_0LD1LE_1LF0LB_1LB0RG_---1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC0RG_1RD1LA_0RD1RE_1RF0RB_1RB0LG_---1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C B E [1] [0] [1] [0] [1;1;0] [1;0;0] [1;1;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=1101 d1a=11 *)
Lemma sbc7_14789_02 : ~halts (TM_from_str "1RB0RD_1RC0LG_1LD1RF_0LE0LA_0LB---_0RG1RB_0RC0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B F G [0] [1] [0;1] [1] [0;0;0;1] [1;1;0;1] [0;1;0;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14789_03 : ~halts (TM_from_str "1RB0RD_1RC0LG_1RD---_1RE1RF_0LF1LA_0RA1LG_1RD0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E A [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_14789_04 : ~halts (TM_from_str "1RB0RD_1RC0RA_0LA0LF_0RE---_1LC0LF_0RA1LG_0LC1LG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E B [0] [0] [1;1;0] [0] [0;0;1;0;1;0] [0;1;1;0;1;0] [1;1;0;1;1;0] [0;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_14789_05 : ~halts (TM_from_str "1RB0RD_1RC0RA_0LA0LF_0RE---_1LC1RB_0LG1LF_0LA1LD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G E B [0] [0] [1;1;0] [0] [0;0;1;0;1;0] [0;1;1;0;1;0] [1;1;0;1;1;0] [0;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_14789_06 : ~halts (TM_from_str "1RB0RD_1RC0RA_0LA0LF_0RE---_1LC1RB_0RA1LG_0LC1LG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E B [0] [0] [1;1;0] [0] [0;0;1;0;1;0] [0;1;1;0;1;0] [1;1;0;1;1;0] [0;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14789_07 : ~halts (TM_from_str "1RB0RD_1RC0RA_0LA0LF_0RE1RB_1LB---_0LG1LF_1RG1RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F B D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14789_08 : ~halts (TM_from_str "1RB0RD_1RC0RA_0LA0LF_0RE1RB_1LC---_0LG1LF_1RG1RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F B D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14789_09 : ~halts (TM_from_str "1RB0RD_1RC0RA_0LA0LF_1RE1RB_0LF---_0LG1LF_1RG1RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F B D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_14789_10 : ~halts (TM_from_str "1RB0RD_1RC0RA_0LA0LG_0RE---_1LF1RB_0LA1LD_0LF1LG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F E B [0] [0] [1;1;0] [0] [0;0;1;0;1;0] [0;1;1;0;1;0] [1;1;0;1;1;0] [0;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14789_11 : ~halts (TM_from_str "1RB0RD_1RC0RA_0LA0LG_1RE1RB_1RF---_0LC1RB_0LD1LG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G B D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=101100 d1=101101 d1a=- *)
Lemma sbc7_14789_12 : ~halts (TM_from_str "1RB0RD_1RC0RA_1LD0RE_1RA0LE_0LG0LF_1LD1LG_1LB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E C B [0] [1] [1;0;0] [1] [1;0;1;1;0;0] [1;0;1;1;0;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14789_13 : ~halts (TM_from_str "1RB0RD_1RC0RA_1RD0LE_0LC1LG_0LF1LE_1RF1RB_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_14789_14 : ~halts (TM_from_str "1RB0RD_1RC0RA_1RD0LE_0LC1RB_1RF1LE_---1RG_1RB1LC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E A B [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.
