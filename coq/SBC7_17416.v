(* SBC7_17416.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17416) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_17416_00 : ~halts (TM_from_str "1RB0LG_0LC1LA_1RB0RD_1RE---_1LF1RC_1LB0LF_1LF0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC1RA_1LB0LD_1LE---_1RF1LC_1RB0RF_1RF0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E F G [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_17416_01 : ~halts (TM_from_str "1RB0LG_0LC1LA_1RB0RD_1RE---_1LF1RC_1LB0LF_1LF1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC1RA_1LB0LD_1LE---_1RF1LC_1RB0RF_1RF1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E F G [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0100 d1=0101 d1a=- *)
Lemma sbc7_17416_02 : ~halts (TM_from_str "1RB0LG_0RC---_1LD1RF_0LE0RA_1RB1LC_0RG0LD_0LD1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC---_1RD1LF_0RE0LA_1LB1RC_0LG0RD_0RD1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D C [1] [0] [0;1] [0] [0;1;0;0] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_17416_03 : ~halts (TM_from_str "1RB0LG_0RC0LB_0LD1RG_1LE---_1RF1LF_1LB0LA_1RD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0RB_0RD1LG_1RE---_1LF1RF_1RB0RA_1LD0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B B F [1] [0] [0;1] [0] [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_17416_04 : ~halts (TM_from_str "1RB0LG_0RC0RD_1LA0LB_1LE0RA_0LF---_1LG0RD_1LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0LD_1RA0RB_1RE0LA_0RF---_1RG0LD_1RC0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B G F [1] [1] [0] [1] [0;1;1;1] [0;1;1;0] [0;0;1;1] (@nil Sym) [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=1101 d1=0101 d1a=01 *)
Lemma sbc7_17416_05 : ~halts (TM_from_str "1RB0LG_0RC0RE_1LD1RB_1RD1LE_0LF0LD_1LA1LC_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0LE_1RD1LB_1LD1RE_0RF0RD_1RA1RC_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B E C [1] [1] [0;1] [1] [1;1;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=0001 d1=1101 d1a=11 *)
Lemma sbc7_17416_06 : ~halts (TM_from_str "1RB0LG_0RC0RF_1LD1RB_0LE1LF_1RC0RD_0LA0RF_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0LF_1RD1LB_0RE1RF_1LC0LD_0RA0LF_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B F G [1] [1] [0;1] [1] [0;0;0;1] [1;1;0;1] [0;1;0;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_17416_07 : ~halts (TM_from_str "1RB0LG_0RC1LA_1LB0RD_1LE1RB_1LF0RF_0LB1RD_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1RA_1RB0LD_1RE1LB_1RF0LF_0RB1LD_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C B E [0] [0] [1;0;0] [0] [1;0;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=1 d0=100111 d1=110111 d1a=11 *)
Lemma sbc7_17416_08 : ~halts (TM_from_str "1RB0LG_0RC1LA_1LD0RA_1LE1RC_1RB1LF_1LB---_1RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1RA_1RD0LA_1RE1LC_1LB1RF_1RB---_1LB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat A F D [0] [1] [0;1] [1] [1;0;0;1;1;1] [1;1;0;1;1;1] [0;1;0;1;0;1] [1;1] [0;0;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_17416_09 : ~halts (TM_from_str "1RB0LG_0RC1LC_1LD1RF_1LE1LA_1LB0LD_0RB0RA_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1RC_1RD1LF_1RE1RA_1RB0RD_0LB0LA_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C E D [0] [1] [0;1;0] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=011100 d1=010010 d1a=- *)
Lemma sbc7_17416_10 : ~halts (TM_from_str "1RB0LG_0RC1RB_0LD0RA_1LE0RF_0LF1LD_1LA0LC_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1LB_0RD0LA_1RE0LF_0RF1RD_1RA0RC_1RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B C D [1] [0] [0;0;1] [0] [0;1;1;1;0;0] [0;1;0;0;1;0] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_17416_11 : ~halts (TM_from_str "1RB0LG_0RC1RB_1RD---_1LE1LB_0LF0LE_1RB1LA_0LE0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1LB_1LD---_1RE1RB_0RF0RE_1LB1RA_0RE0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D E G [1] [0] [0;1;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=0001 d1=1101 d1a=11 *)
Lemma sbc7_17416_12 : ~halts (TM_from_str "1RB0LG_0RC1RD_1LD1RB_1LE1LF_1LF1LF_0LA0RC_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1LD_1RD1LB_1RE1RF_1RF1RF_0RA0LC_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B F G [1] [1] [0;1] [1] [0;0;0;1] [1;1;0;1] [0;1;0;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17416_13 : ~halts (TM_from_str "1RB0LG_1LC0LD_---1LD_1RE0LA_1RF0RF_1LA1RE_0RA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0RD_---1RD_1LE0RA_1LF0LF_1RA1LE_0LA1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F G D [1] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_17416_14 : ~halts (TM_from_str "1RB0LG_1LC0RA_0LA0LD_1LE1RB_1RB1LF_0LC0RF_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LA_0RA0RD_1RE1LB_1LB1RF_0RC0LF_1LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D F [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.
