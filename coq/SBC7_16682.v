(* SBC7_16682.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16682) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16682_00 : ~halts (TM_from_str "1RB1RC_0LC---_0RG1LD_0LE---_1RF0LF_0RA0LB_1RE0RF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E A G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16682_01 : ~halts (TM_from_str "1RB1RC_0LC---_0RG1LD_0LE---_1RF0LF_0RA0LD_1RE0RF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E A G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16682_02 : ~halts (TM_from_str "1RB1RC_0LC---_0RG1LD_0LE0LG_1RF1RB_0RA0LF_1RE0RF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E A G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16682_03 : ~halts (TM_from_str "1RB1RC_0LC---_0RG1LD_0LE0RF_1RF0LF_0RA0LA_1RE0RF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E A G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16682_04 : ~halts (TM_from_str "1RB1RC_0LC---_0RG1LD_0LE1LC_1RF0LF_0RA0LA_1RE0RF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E A G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16682_05 : ~halts (TM_from_str "1RB1RC_0LC---_0RG1LD_1RC0LE_1RF0LF_0RA0LB_1RE0RF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E A G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16682_06 : ~halts (TM_from_str "1RB1RC_0LC---_1LC1RD_0RE0LD_1LF1RG_0LA0RD_0RF1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G D [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_16682_07 : ~halts (TM_from_str "1RB1RC_0LC---_1LE0RD_1RC0RA_1LF1LC_0LG0LB_0RD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RC---_1RE0LD_1LC0LA_1RF1RC_0RG0RB_0LD0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C B C [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_16682_08 : ~halts (TM_from_str "1RB1RC_0LC---_1LE0RD_1RC0RA_1LF1LC_0LG0LB_1RB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RC---_1RE0LD_1LC0LA_1RF1RC_0RG0RB_1LB0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C B C [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_16682_09 : ~halts (TM_from_str "1RB1RC_0LC---_1LE0RD_1RC0RA_1LF1LC_0LG0LB_1RB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RC---_1RE0LD_1LC0LA_1RF1RC_0RG0RB_1LB0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C B C [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_16682_10 : ~halts (TM_from_str "1RB1RC_0LC---_1LF0LD_0RE0RG_0LC1RA_0LG1LF_1RD1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RC---_1RF0RD_0LE0LG_0RC1LA_0RG1RF_1LD1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D D F [1] [0] [0;1] [0] [0;1;1;0] [0;1;1;1] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_16682_11 : ~halts (TM_from_str "1RB1RC_0LC---_1LF0LD_0RE0RG_0LC1RA_0LG1LF_1RD1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RC---_1RF0RD_0LE0LG_0RC1LA_0RG1RF_1LD1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D D F [1] [0] [0;1] [0] [0;1;1;0] [0;1;1;1] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_16682_12 : ~halts (TM_from_str "1RB1RC_0LC---_1LF0RD_1LE0RA_0RA0RA_1LG1LC_1LE0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RC---_1RF0LD_1RE0LA_0LA0LA_1RG1RC_1RE0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C B C [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16682_13 : ~halts (TM_from_str "1RB1RC_0LC---_1RD0LD_0RE1RB_1LB1RF_0RG1LA_0LC0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16682_14 : ~halts (TM_from_str "1RB1RC_0LC---_1RD0LD_1LE1LF_0LF1LA_0LG0RF_1RC0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RC---_1LD0RD_1RE1RF_0RF1RA_0RG0LF_1LC0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat F F A [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.
