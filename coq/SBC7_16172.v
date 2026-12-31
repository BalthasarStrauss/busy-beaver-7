(* SBC7_16172.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16172) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16172_00 : ~halts (TM_from_str "1RB1LE_0RC0RF_1RD1RA_1LE0LA_1RC1LC_1RG0RG_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_16172_01 : ~halts (TM_from_str "1RB1LE_0RC0RF_1RD1RA_1LE0RG_0LA0LF_0RC1LE_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16172_02 : ~halts (TM_from_str "1RB1LE_0RC0RF_1RD1RA_1LE1RD_1RC0LD_1RG0RG_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_16172_03 : ~halts (TM_from_str "1RB1LE_0RC0RF_1RD1RA_1LE1RG_0LA0LF_0RC1RE_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_16172_04 : ~halts (TM_from_str "1RB1LE_0RC0RF_1RD1RA_1RE0LA_0LA0LF_0RC0LG_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_16172_05 : ~halts (TM_from_str "1RB1LE_0RC0RF_1RD1RA_1RE0LA_0LA0LF_0RC1LG_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_16172_06 : ~halts (TM_from_str "1RB1LE_0RC0RF_1RD1RA_1RE0LF_0LA0LF_0RC0LG_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_16172_07 : ~halts (TM_from_str "1RB1LE_0RC0RF_1RD1RA_1RE0LF_0LA0LF_0RC1LG_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_16172_08 : ~halts (TM_from_str "1RB1LE_0RC0RF_1RD1RA_1RE0LF_0LA0LF_0RC1LG_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_16172_09 : ~halts (TM_from_str "1RB1LE_0RC0RF_1RD1RG_1LA0LB_1LF0RB_0LA0RA_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0LF_1LD1LG_1RA0RB_1RF0LB_0RA0LA_---0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E F [1] [1] [0;1] [1] [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_16172_10 : ~halts (TM_from_str "1RB1LE_0RC0RG_0LD---_1LA0RB_1LF0LC_1RG1LF_0RE1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G B [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_16172_11 : ~halts (TM_from_str "1RB1LE_0RC0RG_0LD---_1LA0RD_1LF0LC_1RG0RA_0RE1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B G [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16172_12 : ~halts (TM_from_str "1RB1LE_0RC0RG_0LD---_1RE1LD_0LF0RA_1RA1LD_0RE0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16172_13 : ~halts (TM_from_str "1RB1LE_0RC0RG_0LD---_1RE1LD_0LF0RA_1RA1LD_0RE0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16172_14 : ~halts (TM_from_str "1RB1LE_0RC0RG_0LD---_1RE1LD_0LF0RA_1RA1RC_0RE0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
