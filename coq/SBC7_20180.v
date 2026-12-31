(* SBC7_20180.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20180) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20180_00 : ~halts (TM_from_str "1RB1RD_1RC0LF_0LD0RG_1RF0RE_0RC---_1LB1LA_1RD1RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F D C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_20180_01 : ~halts (TM_from_str "1RB1RD_1RC0LF_1LD0RA_1RC0LE_1LD0LE_0RG1RF_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat D G A [1] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=11 *)
Lemma sbc7_20180_02 : ~halts (TM_from_str "1RB1RD_1RC0LF_1RD0RC_1LE0RB_0LG0LB_0LA0RD_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=11 *)
Lemma sbc7_20180_03 : ~halts (TM_from_str "1RB1RD_1RC0LF_1RD0RC_1LE0RB_1LG0LB_0LA0RD_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=11 *)
Lemma sbc7_20180_04 : ~halts (TM_from_str "1RB1RD_1RC0LF_1RD0RG_1LE0RB_0LF0LB_0LA0RD_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=11 *)
Lemma sbc7_20180_05 : ~halts (TM_from_str "1RB1RD_1RC0LF_1RD0RG_1LE0RB_1LB0LB_0LA1RE_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_20180_06 : ~halts (TM_from_str "1RB1RD_1RC0LG_1LA0RF_0RB1LE_1RA0LF_1RB1LA_---1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F B [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_20180_07 : ~halts (TM_from_str "1RB1RD_1RC0LG_1LD1RD_0RF0LE_1LA1LD_1RC0RB_---1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_20180_08 : ~halts (TM_from_str "1RB1RD_1RC0RA_0LA0LE_1LC0LB_1RG0LF_1LE1RF_---1RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F A B [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=111110 d1=111111 d1a=- *)
Lemma sbc7_20180_09 : ~halts (TM_from_str "1RB1RD_1RC0RA_0RD1LD_1LC0LE_1LF1LA_1RD0LG_---1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC0LA_0LD1RD_1RC0RE_1RF1RA_1LD0RG_---1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B E D [1] [0] [0;1;1] [0] [1;1;1;1;1;0] [1;1;1;1;1;1] [0;1;1;0;1;1] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=111110 d1=111111 d1a=- *)
Lemma sbc7_20180_10 : ~halts (TM_from_str "1RB1RD_1RC0RA_0RD1LD_1LC0LE_1LF1LA_1RE0LG_---1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC0LA_0LD1RD_1RC0RE_1RF1RA_1LE0RG_---1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B E D [1] [0] [0;1;1] [0] [1;1;1;1;1;0] [1;1;1;1;1;1] [0;1;1;0;1;1] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=111110 d1=111111 d1a=- *)
Lemma sbc7_20180_11 : ~halts (TM_from_str "1RB1RD_1RC0RA_0RD1LD_1LC0LE_1LF1LG_1RD0LA_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC0LA_0LD1RD_1RC0RE_1RF1RG_1LD0RA_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B E D [1] [0] [0;1;1] [0] [1;1;1;1;1;0] [1;1;1;1;1;1] [0;1;1;0;1;1] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=111110 d1=111111 d1a=- *)
Lemma sbc7_20180_12 : ~halts (TM_from_str "1RB1RD_1RC0RA_0RD1LD_1LC0LE_1LF1LG_1RD0RC_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC0LA_0LD1RD_1RC0RE_1RF1RG_1LD0LC_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B E D [1] [0] [0;1;1] [0] [1;1;1;1;1;0] [1;1;1;1;1;1] [0;1;1;0;1;1] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=111110 d1=111111 d1a=- *)
Lemma sbc7_20180_13 : ~halts (TM_from_str "1RB1RD_1RC0RA_0RD1LD_1LC0LE_1LF1LG_1RD1LC_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC0LA_0LD1RD_1RC0RE_1RF1RG_1LD1RC_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B E D [1] [0] [0;1;1] [0] [1;1;1;1;1;0] [1;1;1;1;1;1] [0;1;1;0;1;1] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=111110 d1=111111 d1a=- *)
Lemma sbc7_20180_14 : ~halts (TM_from_str "1RB1RD_1RC0RA_0RD1RF_1LC0LE_1LF1LA_1RC1LG_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC0LA_0LD1LF_1RC0RE_1RF1RA_1LC1RG_---1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B E D [1] [0] [0;1;1] [0] [1;1;1;1;1;0] [1;1;1;1;1;1] [0;1;1;0;1;1] (@nil Sym) [1;1;1;0] 15000%N. Qed.
