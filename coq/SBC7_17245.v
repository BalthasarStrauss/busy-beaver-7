(* SBC7_17245.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17245) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=010011 d1=010101 d1a=- *)
Lemma sbc7_17245_00 : ~halts (TM_from_str "1RB1RG_0LC0RF_1LA1LD_0LE---_1LB0RC_0RE0RA_0RA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC0LF_1RA1RD_0RE---_1RB0LC_0LE0LA_0LA0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C B G [0] [1] [0;0;1] [1] [0;1;0;0;1;1] [0;1;0;1;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=010011 d1=010101 d1a=- *)
Lemma sbc7_17245_01 : ~halts (TM_from_str "1RB1RG_0LC0RF_1LA1LD_0LE---_1LB0RC_0RE0RG_1RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC0LF_1RA1RD_0RE---_1RB0LC_0LE0LG_1LB0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C B D [0] [1] [0;0;1] [1] [0;1;0;0;1;1] [0;1;0;1;0;1] [0;0;1;0;0;1] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=010011 d1=010101 d1a=- *)
Lemma sbc7_17245_02 : ~halts (TM_from_str "1RB1RG_0LC0RF_1LA1LD_0LE1LD_1LB0RC_0RE0RA_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC0LF_1RA1RD_0RE1RD_1RB0LC_0LE0LA_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C B D [0] [1] [0;0;1] [1] [0;1;0;0;1;1] [0;1;0;1;0;1] [0;0;1;0;0;1] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=010011 d1=010101 d1a=- *)
Lemma sbc7_17245_03 : ~halts (TM_from_str "1RB1RG_0LC0RF_1LA1LD_1RC0LE_1LB0RC_0RE0RA_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC0LF_1RA1RD_1LC0RE_1RB0LC_0LE0LA_---0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C B D [0] [1] [0;0;1] [1] [0;1;0;0;1;1] [0;1;0;1;0;1] [0;0;1;0;0;1] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_17245_04 : ~halts (TM_from_str "1RB1RG_0LC0RF_1LA1RD_1LE0RE_0RB0LC_1RD---_0RA0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E F [1] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17245_05 : ~halts (TM_from_str "1RB1RG_0LC0RF_1LA1RD_1LE0RE_0RB0LE_1RD---_0RF0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17245_06 : ~halts (TM_from_str "1RB1RG_0LC0RF_1LD1RC_1RE0LC_1RA0RA_0RE1LD_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B E [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=0 qR=1 d0=0111 d1=0101 d1a=0101 *)
Lemma sbc7_17245_07 : ~halts (TM_from_str "1RB1RG_0LC0RF_1RD0LD_0RE0LB_1LB1RF_0RA1RC_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat D G F [0] [1] [0;1] [1] [0;1;1;1] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_17245_08 : ~halts (TM_from_str "1RB1RG_0LC0RF_1RD0LD_0RE0LB_1RF0RE_1LD0RA_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C E A [0] [0] [0;1;0;1] [0] [0;0;1;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_17245_09 : ~halts (TM_from_str "1RB1RG_0LC0RF_1RD1LC_1RA0LE_0LA0LC_---0RA_0RD0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F G [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_17245_10 : ~halts (TM_from_str "1RB1RG_0LC0RF_1RD1LC_1RA0LE_0RD0LC_---0RA_0RD0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F G [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1010 d1=0110 d1a=- *)
Lemma sbc7_17245_11 : ~halts (TM_from_str "1RB1RG_0LC0RF_1RE1LD_0LB0LE_0RA1LC_0LG1RE_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC0LF_1LE1RD_0RB0RE_0LA1RC_0RG1LE_1RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [1;0;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17245_12 : ~halts (TM_from_str "1RB1RG_0LC0RF_1RF0RD_0LE---_1LB1RC_0RE0LA_1LG0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B C F [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=- *)
Lemma sbc7_17245_13 : ~halts (TM_from_str "1RB1RG_0LC0RG_1RF0LD_1LE1LF_1RD0LB_1LC0RA_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC0LG_1LF0RD_1RE1RF_1LD0RB_1RC0LA_1LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [1;0] [0] [0;1;0;0] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17245_14 : ~halts (TM_from_str "1RB1RG_0LC0RG_1RG1LD_0LE0RA_1LF0LB_1LB0RB_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC0LG_1LG1RD_0RE0LA_1RF0RB_1RB0LB_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
