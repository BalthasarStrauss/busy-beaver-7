(* SBC7_12634.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12634) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_12634_00 : ~halts (TM_from_str "1RB1RB_0LC---_0RD1LD_1RE0LF_1RA1RC_1LG0RC_0LA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E D [0] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12634_01 : ~halts (TM_from_str "1RB1RB_0LC0RD_1LG1LD_0LE0RD_1RF0LB_1RC---_0LF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0RC0LD_1RG1RD_0RE0LD_1LF0RB_1LC---_0RF0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat D D B [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12634_02 : ~halts (TM_from_str "1RB1RB_0RC0LD_1LD1LE_0LE---_0RG1LF_0LB0RA_0LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC0RD_1RD1RE_0RE---_0LG1RF_0RB0LA_0RA0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12634_03 : ~halts (TM_from_str "1RB1RB_0RC0RF_1RD0LE_1LC1RA_1LC1RE_1RD0RG_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=00110 d1=10110 d1a=1 *)
Lemma sbc7_12634_04 : ~halts (TM_from_str "1RB1RB_0RC0RG_0LD0RE_1RE1LC_0RF0LF_1LC1RA_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D F B [0] [0] [1;0;0] [0] [0;0;1;1;0] [1;0;1;1;0] [1;0;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=100 d1=111 d1a=111 *)
Lemma sbc7_12634_05 : ~halts (TM_from_str "1RB1RB_0RC0RG_1LD0LE_1RC0RB_1RF1LE_---1RG_1RA0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B A [1] [1] [1] [1] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_12634_06 : ~halts (TM_from_str "1RB1RB_1LC0RF_0LD0LB_0RE0RG_1RF0RC_0LA1RD_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C C D [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12634_07 : ~halts (TM_from_str "1RB1RB_1LC1RF_1RF0LD_1LE---_1RB0LG_1LG1LE_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC1LF_1LF0RD_1RE---_1LB0RG_1RG1RE_0RC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_12634_08 : ~halts (TM_from_str "1RB1RB_1RC0RA_1LD0LA_0LF1LE_1LD0LD_1LG1LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1LC0LA_1RD0RA_0RF1RE_1RD0RD_1RG1RG_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C E D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_12634_09 : ~halts (TM_from_str "1RB1RB_1RC0RA_1LD0LA_1LF1LE_1LD0LD_1LG0RA_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1LC0LA_1RD0RA_1RF1RE_1RD0RD_1RG0LA_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C E D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_12634_10 : ~halts (TM_from_str "1RB1RB_1RC0RF_1LD0LA_0LF1LE_0LG0LD_0RA---_1LD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1LC0LF_1RD0RA_0RF1RE_0RG0RD_0LA---_1RD0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=0 d0=1000 d1=1110 d1a=111 *)
Lemma sbc7_12634_11 : ~halts (TM_from_str "1RB1RB_1RC1LE_1LD0LG_1LF1LB_0LC1RE_0RA---_0LB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1LC1RE_1RD0RG_1RF1RB_0RC1LE_0LA---_0RB0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat C C B [1] [0] [1;0] [0] [1;0;0;0] [1;1;1;0] [1;0;1;0] [1;1;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12634_12 : ~halts (TM_from_str "1RB1RC_0LA---_0RD0RG_1LE0LD_0LF1LE_1RG1RC_1RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12634_13 : ~halts (TM_from_str "1RB1RC_0LA0LA_0RD0LC_1LE1RF_1LA0RC_0RE0RG_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D E [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12634_14 : ~halts (TM_from_str "1RB1RC_0LA0LF_0RD0LC_1LE1RF_1LA0RG_0RE1RG_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D E [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
