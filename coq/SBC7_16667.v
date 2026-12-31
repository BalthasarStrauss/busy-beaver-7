(* SBC7_16667.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16667) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16667_00 : ~halts (TM_from_str "1RB1RC_0LA0RC_1LD1RG_1RF0LE_0LD0RB_1RA0RA_---0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16667_01 : ~halts (TM_from_str "1RB1RC_0LA0RC_1LD1RG_1RF0LE_0LD1RB_1RA0RA_---0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16667_02 : ~halts (TM_from_str "1RB1RC_0LA0RC_1LD1RG_1RF0LE_0LD1RC_1RA0RA_---0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16667_03 : ~halts (TM_from_str "1RB1RC_0LA0RC_1RD1LE_1LA0RF_1LA0LE_0RB0RG_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16667_04 : ~halts (TM_from_str "1RB1RC_0LA0RC_1RD1LE_1RE0RG_0LF---_1RB1LF_0RB0LD") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat F C G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16667_05 : ~halts (TM_from_str "1RB1RC_0LA0RC_1RD1LG_1LE0RE_0RB0LF_1LA0LD_---0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16667_06 : ~halts (TM_from_str "1RB1RC_0LA0RD_0LD---_1RF1LE_0LF1LC_0RG0LB_1LC1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA0LD_0RD---_1LF1RE_0RF1RC_0LG0RB_1RC1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E B [1] [1] [0;0] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16667_07 : ~halts (TM_from_str "1RB1RC_0LA0RD_0LD0RF_1RG1RE_0LC0LG_1LE---_1RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C B E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16667_08 : ~halts (TM_from_str "1RB1RC_0LA0RD_0RD0LC_1LE1RF_1LA---_0RG0RE_0LA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D G [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16667_09 : ~halts (TM_from_str "1RB1RC_0LA0RD_0RD0LC_1LE1RF_1LA---_0RG0RE_1LA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D G [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16667_10 : ~halts (TM_from_str "1RB1RC_0LA0RD_0RD0LC_1LE1RF_1LA---_0RG1RE_0LA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D G [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16667_11 : ~halts (TM_from_str "1RB1RC_0LA0RD_0RD0LC_1LE1RF_1LA0RC_0RE0RG_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D E [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16667_12 : ~halts (TM_from_str "1RB1RC_0LA0RD_0RD0LC_1LE1RF_1LA0RC_0RE0RG_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D E [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16667_13 : ~halts (TM_from_str "1RB1RC_0LA0RD_0RD0LC_1LE1RF_1LA0RC_0RE1RG_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D E [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16667_14 : ~halts (TM_from_str "1RB1RC_0LA0RD_0RD0LC_1LE1RF_1LA0RC_0RE1RG_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D E [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
