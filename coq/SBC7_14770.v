(* SBC7_14770.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14770) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=0111 d1a=011 *)
Lemma sbc7_14770_00 : ~halts (TM_from_str "1RB0RD_1LC1LA_1RC1RA_1RE0LE_1LB0RF_1RD0RG_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E D [1] [1] [1;0] [1] [1;0;0;1] [0;1;1;1] [1;0;1;0] [0;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=0111 d1a=011 *)
Lemma sbc7_14770_01 : ~halts (TM_from_str "1RB0RD_1LC1LA_1RC1RA_1RE0LE_1LB0RF_1RD0RG_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E D [1] [1] [1;0] [1] [1;0;0;1] [0;1;1;1] [1;0;1;0] [0;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14770_02 : ~halts (TM_from_str "1RB0RD_1LC1LA_1RD0LD_0RE0LD_1LF1RG_0LC---_0RA1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0111 d1a=011 *)
Lemma sbc7_14770_03 : ~halts (TM_from_str "1RB0RD_1LC1LC_1RE0RA_1RC0LG_1LF0RD_1LB0LD_1LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B C B [1] [1] [1;0] [1] [0;0;0;1] [0;1;1;1] [1;0;1;0] [0;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14770_04 : ~halts (TM_from_str "1RB0RD_1LC1LD_0LD0LB_0LE0RD_1RA0LF_0LB1LG_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1RD_0RD0RB_0RE0LD_1LA0RF_0RB1RG_1RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat B B E [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14770_05 : ~halts (TM_from_str "1RB0RD_1LC1LD_0LD1LB_1RE1LF_0RB0LA_0LG---_1RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1RD_0RD1RB_1LE1RF_0LB0RA_0RG---_1LB0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1010 d1a=- *)
Lemma sbc7_14770_06 : ~halts (TM_from_str "1RB0RD_1LC1LD_0LE0LD_0LE0LG_1RF1LB_0RA0LB_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1RD_0RE0RD_0RE0RG_1LF1RB_0LA0RB_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [1] [1;0] [1] [1;0;0;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14770_07 : ~halts (TM_from_str "1RB0RD_1LC1LD_0LE0RB_0LE0RA_1RA1LF_0LG---_1LB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1RD_0RE0LB_0RE0LA_1LA1RF_0RG---_1RB0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B E G [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14770_08 : ~halts (TM_from_str "1RB0RD_1LC1LD_0LE0RB_0LE0RA_1RA1LF_0LG---_1LB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1RD_0RE0LB_0RE0LA_1LA1RF_0RG---_1RB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B E G [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14770_09 : ~halts (TM_from_str "1RB0RD_1LC1LD_0LF0RA_0RE---_1RF0LD_1RG0LG_0RB1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G F D [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001111 d1=001101 d1a=- *)
Lemma sbc7_14770_10 : ~halts (TM_from_str "1RB0RD_1LC1LD_0LG0LD_1LE0RG_1LF---_0LC0RB_1RA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1RD_0RG0RD_1RE0LG_1RF---_0RC0LB_1LA0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C E F [0] [1] [0;1;0] [1] [0;0;1;1;1;1] [0;0;1;1;0;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=111101 d1=111111 d1a=11 *)
Lemma sbc7_14770_11 : ~halts (TM_from_str "1RB0RD_1LC1LD_0RA0RB_1LE0RE_1LF0LG_1LB0LE_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1RD_0LA0LB_1RE0LE_1RF0RG_1RB0RE_1LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A F B [0] [1] [1;0;0] [1] [1;1;1;1;0;1] [1;1;1;1;1;1] [1;0;0;1;0;0] [1;1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1010 d1a=- *)
Lemma sbc7_14770_12 : ~halts (TM_from_str "1RB0RD_1LC1LD_0RB0LD_0LE0LG_1RF1LB_0RA0LB_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1RD_0LB0RD_0RE0RG_1LF1RB_0LA0RB_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [1] [1;0] [1] [1;0;0;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_14770_13 : ~halts (TM_from_str "1RB0RD_1LC1LD_0RG1LD_0LE0LF_0RA0LC_1RC---_1LB1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1RD_0LG1RD_0RE0RF_0LA0RC_1LC---_1RB1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [1] [1;0] [1] [1;0;1;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=111110 d1=111111 d1a=- *)
Lemma sbc7_14770_14 : ~halts (TM_from_str "1RB0RD_1LC1LE_---0LD_1RA1RF_0RE1LD_1LG0LB_0LD1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1RE_---0RD_1LA1LF_0LE1RD_1RG0RB_0RD1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A B F [1] [0] [0;1;1] [0] [1;1;1;1;1;0] [1;1;1;1;1;1] [0;1;1;0;1;1] (@nil Sym) [1;1;1;0] 15000%N. Qed.
