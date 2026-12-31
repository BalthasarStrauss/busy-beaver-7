(* SBC7_17216.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17216) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17216_00 : ~halts (TM_from_str "1RB1RF_1RC0LD_1LB0RE_1LE1LB_1RA0RG_1RA0RA_---1LD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17216_01 : ~halts (TM_from_str "1RB1RF_1RC0LD_1LB1LC_1RE1LD_1RA1LB_0RA0RG_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17216_02 : ~halts (TM_from_str "1RB1RF_1RC0LD_1LB1LD_1RE1LD_1RA1LB_0RA0RG_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=011001 d1=101001 d1a=101 *)
Lemma sbc7_17216_03 : ~halts (TM_from_str "1RB1RF_1RC0LD_1LB1LE_1LA1LC_0LG0LA_1LF0RA_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC0RD_1RB1RE_1RA1RC_0RG0RA_1RF0LA_1RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A B C [0] [1] [1;0;0] [1] [0;1;1;0;0;1] [1;0;1;0;0;1] [1;0;0;1;0;0] [1;0;1] [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17216_04 : ~halts (TM_from_str "1RB1RF_1RC0LD_1LB1LF_1RE1LD_1RA1LB_0RA0RG_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_17216_05 : ~halts (TM_from_str "1RB1RF_1RC0LD_1LB1RE_---1LB_0LF1RA_0RC0RG_1LE1LF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F E A [0] [1] [1;1;1] [1] [0;1;1;1] [1;1;1;1] [1;1;1;1] [1] [1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_17216_06 : ~halts (TM_from_str "1RB1RF_1RC0LD_1LB1RE_---1LB_0LF1RA_0RC0RG_1LE1RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F E A [0] [1] [1;1;1] [1] [0;1;1;1] [1;1;1;1] [1;1;1;1] [1] [1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17216_07 : ~halts (TM_from_str "1RB1RF_1RC0LD_1LB1RE_1LB1RC_1RA1RG_---0RE_0LB0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A E [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17216_08 : ~halts (TM_from_str "1RB1RF_1RC0LD_1LB1RE_1LB1RD_1RA1RG_---0RE_0LB0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A E [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17216_09 : ~halts (TM_from_str "1RB1RF_1RC0LD_1LB1RF_1RE1LD_0RE1LB_0RA0RG_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_17216_10 : ~halts (TM_from_str "1RB1RF_1RC0LD_1LD---_0RA1RE_0LF0LD_1RG1LE_0RA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A G [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_17216_11 : ~halts (TM_from_str "1RB1RF_1RC0LD_1RD0LA_1LB0LE_0RG1RD_0RG---_1RA0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B G F [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17216_12 : ~halts (TM_from_str "1RB1RF_1RC0LD_1RD1RB_0RE0RC_1RF0LG_1LE---_0LA1RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G D B [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17216_13 : ~halts (TM_from_str "1RB1RF_1RC0LD_1RD1RB_0RE0RC_1RF0LG_1LE---_0LA1RG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G D B [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17216_14 : ~halts (TM_from_str "1RB1RF_1RC0LD_1RD1RF_0LE1RF_0LA1LE_0RB0RG_---0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.
