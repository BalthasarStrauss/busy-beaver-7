(* SBC7_14642.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14642) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_14642_00 : ~halts (TM_from_str "1RB0RC_1LA0RG_0RF0LD_1LE1RA_0RD1LF_0LB0RB_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B D F [0] [0] [1;1;0] [0] [0;0;0;0;1;0] [0;1;0;0;1;0] [1;1;0;1;1;0] [0;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_14642_01 : ~halts (TM_from_str "1RB0RC_1LA0RG_1LA0LD_1LE1RA_0RD1LF_0LC---_0RD0RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C D G [0] [0] [1;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_14642_02 : ~halts (TM_from_str "1RB0RC_1LA0RG_1LA0LD_1LE1RA_0RD1LF_0LC---_0RD0RG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C D G [0] [0] [1;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14642_03 : ~halts (TM_from_str "1RB0RC_1LA0RG_1LE1LD_0LE---_0RF0LE_0LB0RB_1RA1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14642_04 : ~halts (TM_from_str "1RB0RC_1LA1LC_0LD1LD_0RE0LG_1LG1RF_0RC0RG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA1RC_0RD1RD_0LE0RG_1RG1LF_0LC0LG_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C B D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=010001 d1=010010 d1a=- *)
Lemma sbc7_14642_05 : ~halts (TM_from_str "1RB0RC_1LA1LC_0LF1RD_0RE0RD_1RF1RG_1LB0LC_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F B E [0] [1] [1;1;0] [1] [0;1;0;0;0;1] [0;1;0;0;1;0] [1;1;0;1;1;0] (@nil Sym) [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_14642_06 : ~halts (TM_from_str "1RB0RC_1LA1LC_0LG1LD_1RE---_1LB0RF_0LE1RG_0RA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA1RC_0RG1RD_1LE---_1RB0LF_0RE1LG_0LA0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B C [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14642_07 : ~halts (TM_from_str "1RB0RC_1LA1LC_1LE1RD_1LB1RB_0LB0LF_1LG0LG_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA1RC_1RE1LD_1RB1LB_0RB0RF_1RG0RG_---1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14642_08 : ~halts (TM_from_str "1RB0RC_1LA1LC_1LG1LD_0RE---_0LB1RF_0RC0RE_0LB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA1RC_1RG1RD_0LE---_0RB1LF_0LC0LE_0RB0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C B G [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14642_09 : ~halts (TM_from_str "1RB0RC_1LA1LC_1LG1LD_0RE---_0LB1RF_0RC0RE_0LB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA1RC_1RG1RD_0LE---_0RB1LF_0LC0LE_0RB0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C B G [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14642_10 : ~halts (TM_from_str "1RB0RC_1LA1LD_---1LD_0LE0RD_1RA1LF_0LG0LA_1RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA1RD_---1RD_0RE0LD_1LA1RF_0RG0RA_1LB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E G [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14642_11 : ~halts (TM_from_str "1RB0RC_1LA1LD_---1LD_0LE0RD_1RF1LG_1RB0LD_0LF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA1RD_---1RD_0RE0LD_1LF1RG_1LB0RD_0RF0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E F [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14642_12 : ~halts (TM_from_str "1RB0RC_1LA1LD_0LF1LD_0LE0RD_1RA1LC_1RB0LG_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA1RD_0RF1RD_0RE0LD_1LA1RC_1LB0RG_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E F [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14642_13 : ~halts (TM_from_str "1RB0RC_1LA1LD_0LF1LD_0LE0RD_1RF1LC_1RB0LG_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA1RD_0RF1RD_0RE0LD_1LF1RC_1LB0RG_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E F [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=011101 d1=011110 d1a=- *)
Lemma sbc7_14642_14 : ~halts (TM_from_str "1RB0RC_1LA1LD_1LE0LB_---1LC_1RE0RF_1RG1RF_0RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C F [1] [0] [0;0;1] [0] [0;1;1;1;0;1] [0;1;1;1;1;0] [0;1;1;0;1;1] (@nil Sym) [1;1;0;1] 15000%N. Qed.
