(* SBC7_14066.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14066) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=10 d1=11 d1a=- *)
Lemma sbc7_14066_00 : ~halts (TM_from_str "1RB0LE_1RC0RA_1LD0RF_1LF0LA_1LA1LG_0LD0RC_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LA_1RD0LF_1RF0RA_1RA1RG_0RD0LC_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F D F [0] [0] [0] [0] [1;0] [1;1] [0;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=0010 d1=0110 d1a=01 *)
Lemma sbc7_14066_01 : ~halts (TM_from_str "1RB0LE_1RC0RA_1LD1RF_---0LA_1LA1LG_0LF1RG_1RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LA_1RD1LF_---0RA_1RA1RG_0RF1LG_1LB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B E A [1] [0] [1] [0] [0;0;1;0] [0;1;1;0] [1;1;1;1] [0;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=1000 d1=1001 d1a=- *)
Lemma sbc7_14066_02 : ~halts (TM_from_str "1RB0LE_1RC0RA_1LD1RF_---0LA_1LA1LG_1LF1RA_0RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LA_1RD1LF_---0RA_1RA1RG_1RF1LA_0LB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F D G [1] [0] [1] [0] [1;0;0;0] [1;0;0;1] [1;1;1;1] (@nil Sym) [1;0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_14066_03 : ~halts (TM_from_str "1RB0LE_1RC0RA_1LD1RF_1RA1LD_0RB0LD_0RG0RB_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C B [1] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_14066_04 : ~halts (TM_from_str "1RB0LE_1RC0RA_1LD1RF_1RA1LD_0RB0LD_0RG0RB_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C B [1] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_14066_05 : ~halts (TM_from_str "1RB0LE_1RC0RA_1LD1RF_1RA1LD_0RB0LD_1RG0RB_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F A [1] [1] [1;1] [1] [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_14066_06 : ~halts (TM_from_str "1RB0LE_1RC0RA_1LD1RF_1RA1LD_1RG0LD_1RG0RB_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F A [1] [1] [1;1] [1] [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_14066_07 : ~halts (TM_from_str "1RB0LE_1RC0RA_1RD0RB_0RE1LG_0LF0LD_1LA---_0LC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A A B [1] [0] [0;0;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=000010 d1=101010 d1a=101 *)
Lemma sbc7_14066_08 : ~halts (TM_from_str "1RB0LE_1RC0RA_1RD0RE_1LA0LG_0LD1LF_0RB0LD_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LA_1LD0LE_1RA0RG_0RD1RF_0LB0RD_1RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;0;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1;0;1] [0;0;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=011 d1a=01 *)
Lemma sbc7_14066_09 : ~halts (TM_from_str "1RB0LE_1RC0RA_1RD0RG_1LE---_1RB0LF_1LE1LA_1RG1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LA_1LD0LG_1RE---_1LB0RF_1RE1RA_1LG1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat G A F [0] [1] [1] [1] [0;0;1] [0;1;1] [1;1;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=000010 d1=101010 d1a=101 *)
Lemma sbc7_14066_10 : ~halts (TM_from_str "1RB0LE_1RC0RA_1RD1LA_1LA0LG_0LD1LF_0RB0LD_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LA_1LD1RA_1RA0RG_0RD1RF_0LB0RD_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;0;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1;0;1] [0;0;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=000010 d1=101010 d1a=101 *)
Lemma sbc7_14066_11 : ~halts (TM_from_str "1RB0LE_1RC0RA_1RD1LA_1LA0LG_1RG1LF_0RB0LD_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LA_1LD1RA_1RA0RG_1LG1RF_0LB0RD_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;0;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1;0;1] [0;0;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14066_12 : ~halts (TM_from_str "1RB0LE_1RC0RB_0LD0RD_1RG1RE_1LA1RF_0LA---_1RA1LB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A B D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14066_13 : ~halts (TM_from_str "1RB0LE_1RC0RB_0LD0RF_0LA1RE_1LA1RD_1RG---_1RA1LB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A B F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14066_14 : ~halts (TM_from_str "1RB0LE_1RC0RB_0LD0RF_1LA1RD_0RC0LE_1RG---_1RA1LB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A B F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
