(* SBC7_14720.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14720) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14720_00 : ~halts (TM_from_str "1RB0RD_0LC0RA_0RF0LD_0LE1LG_1RC1LB_1LD0RD_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC0LA_0LF0RD_0RE1RG_1LC1RB_1RD0LD_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14720_01 : ~halts (TM_from_str "1RB0RD_0LC0RA_0RF0LD_0LE1LG_1RC1LB_1LD1LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC0LA_0LF0RD_0RE1RG_1LC1RB_1RD1RG_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14720_02 : ~halts (TM_from_str "1RB0RD_0LC0RA_0RF0LD_0LE1LG_1RC1LB_1LD1LG_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC0LA_0LF0RD_0RE1RG_1LC1RB_1RD1RG_1LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14720_03 : ~halts (TM_from_str "1RB0RD_0LC0RA_0RG0LD_0LE---_1RF1LB_0RG1RD_1LD1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC0LA_0LG0RD_0RE---_1LF1RB_0LG1LD_1RD1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G E C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_14720_04 : ~halts (TM_from_str "1RB0RD_0LC0RA_1LE0RD_1LB0RF_1RD0LC_0RG1LA_---1LC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C A F [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_14720_05 : ~halts (TM_from_str "1RB0RD_0LC0RA_1LE0RD_1LB1RF_1RD0LC_0RG0RA_---1LA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C A F [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_14720_06 : ~halts (TM_from_str "1RB0RD_0LC0RA_1LE0RD_1LB1RF_1RD0LC_1RG0RA_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C A F [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_14720_07 : ~halts (TM_from_str "1RB0RD_0LC0RA_1LE0RD_1LB1RG_0LF0LC_1RF1RA_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C B G [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_14720_08 : ~halts (TM_from_str "1RB0RD_0LC0RA_1LE0RD_1LB1RG_1RF0LC_---1RA_1RE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C A G [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14720_09 : ~halts (TM_from_str "1RB0RD_0LC0RA_1RF0LD_0RE0RG_1LB1RC_0RE1LB_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14720_10 : ~halts (TM_from_str "1RB0RD_0LC0RA_1RF0LD_0RE1RG_1LB1RC_0RE1LB_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14720_11 : ~halts (TM_from_str "1RB0RD_0LC0RA_1RG0LD_0RE1RF_1LF1RC_0LC---_0RE1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14720_12 : ~halts (TM_from_str "1RB0RD_0LC0RB_0RE0LD_1LA1LG_1RF1LG_1LC0RE_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC0LB_0LE0RD_1RA1RG_1LF1RG_1RC0LE_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D B [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_14720_13 : ~halts (TM_from_str "1RB0RD_0LC0RB_0RF1RD_1LA0LE_1LF1RA_0RE1LG_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D E B [0] [0] [1;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_14720_14 : ~halts (TM_from_str "1RB0RD_0LC0RB_1LA1LD_1LE1RG_1LF1LB_1RB0LB_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC0LB_1RA1RD_1RE1LG_1RF1RB_1LB0RB_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F C E [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.
