(* SBC7_19545.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19545) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19545_00 : ~halts (TM_from_str "1RB1LC_1RC0RF_0LD0RE_1RE1LD_0LG0RA_1RA0LB_---1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19545_01 : ~halts (TM_from_str "1RB1LC_1RC0RF_0LD0RE_1RE1LD_0RG0RA_1RA0LB_---1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19545_02 : ~halts (TM_from_str "1RB1LC_1RC0RF_0LD1RE_1RA1LD_0RG0RA_0RE0LD_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19545_03 : ~halts (TM_from_str "1RB1LC_1RC0RF_0LD1RE_1RA1LD_0RG0RA_0RE0LE_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19545_04 : ~halts (TM_from_str "1RB1LC_1RC0RF_0LD1RE_1RA1LD_1RG0RA_0RE0LD_1LB---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19545_05 : ~halts (TM_from_str "1RB1LC_1RC0RF_0LD1RE_1RA1LD_1RG0RA_0RE0LD_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19545_06 : ~halts (TM_from_str "1RB1LC_1RC0RF_0LD1RE_1RA1LD_1RG0RA_0RE0LE_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_19545_07 : ~halts (TM_from_str "1RB1LC_1RC0RF_0RD1LF_1LE1RB_0LA1LG_0LE0LG_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC0LF_0LD1RF_1RE1LB_0RA1RG_0RE0RG_---0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D A E [0] [0] [1;1;0] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [1;1;0;1;1;0] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_19545_08 : ~halts (TM_from_str "1RB1LC_1RC0RG_1LD0LB_0LG0LE_0LF0LF_1LG---_0RA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC0LG_1RD0RB_0RG0RE_0RF0RF_1RG---_0LA0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B F E [1] [0] [0;0;1] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;0;1;0;0;1] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_19545_09 : ~halts (TM_from_str "1RB1LC_1RC0RG_1LD0LB_0LG0LE_0LF1RF_1LG---_0RA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC0LG_1RD0RB_0RG0RE_0RF1LF_1RG---_0LA0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B F E [1] [0] [0;0;1] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;0;1;0;0;1] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_19545_10 : ~halts (TM_from_str "1RB1LC_1RC0RG_1LD1LA_---1LE_1RG0LF_0LB1RB_1LF1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC0LG_1RD1RA_---1RE_1LG0RF_0RB1LB_1RF1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B B F [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19545_11 : ~halts (TM_from_str "1RB1LC_1RC1LB_0LD0LD_0RE0RD_1LF1RB_0LG---_0LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC1RB_0RD0RD_0LE0LD_1RF1LB_0RG---_0RA0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E G D [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_19545_12 : ~halts (TM_from_str "1RB1LC_1RC1LB_0RD0RB_0LE0LG_1LF0LC_1RA1LD_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC1RB_0LD0LB_0RE0RG_1RF0RC_1LA1RD_1RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C C D [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19545_13 : ~halts (TM_from_str "1RB1LC_1RC1LB_1LD0RA_0LG0RE_---0RF_1LD1RB_0LA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC1RB_1RD0LA_0RG0LE_---0LF_1RD1LB_0RA0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F G D [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_19545_14 : ~halts (TM_from_str "1RB1LC_1RC1LB_1RD1RF_0LE0RG_1RG0LB_---0RE_1LD1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D G [1] [1] [1;1;1] [1] [1;1;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;1] 15000%N. Qed.
