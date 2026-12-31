(* SBC7_13452.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13452) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13452_00 : ~halts (TM_from_str "1RB0LC_1LA0LE_1RD1LG_1RB0LE_0LC0RF_1RD---_0LD1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0RE_1LD1RG_1LB0RE_0RC0LF_1LD---_0RD1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C D [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_13452_01 : ~halts (TM_from_str "1RB0LC_1LA0LF_0LD---_1RE1LB_0LD1RG_0LG0RD_0RA0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0RF_0RD---_1LE1RB_0RD1LG_0RG0LD_0LA0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A D G [0] [0] [1;1;0] [0] [0;0;0;0;1;0] [0;1;0;0;1;0] [1;1;0;1;1;0] [0;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_13452_02 : ~halts (TM_from_str "1RB0LC_1LA0LF_0LD0LA_1RE1LB_0LD1RG_1RB0RD_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0RF_0RD0RA_1LE1RB_0RD1LG_1LB0LD_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F D C [0] [0] [1;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_13452_03 : ~halts (TM_from_str "1RB0LC_1LA0LF_0LD0LC_1RE1LB_0LD1RG_1RB0RD_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0RF_0RD0RC_1LE1RB_0RD1LG_1LB0LD_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F D C [0] [0] [1;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_13452_04 : ~halts (TM_from_str "1RB0LC_1LA0LF_1RD1LB_1RE1RA_0RG1RA_0LE0RC_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D A [0] [1] [0;1] [1] [0;1;1;1] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_13452_05 : ~halts (TM_from_str "1RB0LC_1LA0LF_1RD1LB_1RE1RA_1RG1RA_0LE0RC_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D A [0] [1] [0;1] [1] [0;1;1;1] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13452_06 : ~halts (TM_from_str "1RB0LC_1LA0LF_1RD1LE_0LE---_0RG1LB_0LA1RE_1RB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0RF_1LD1RE_0RE---_0LG1RB_0RA1LE_1LB0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13452_07 : ~halts (TM_from_str "1RB0LC_1LA0LF_1RD1LG_0LE0RA_0RA1LB_0LA1RG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0RF_1LD1RG_0RE0LA_0LA1RB_0RA1LG_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13452_08 : ~halts (TM_from_str "1RB0LC_1LA0LF_1RD1LG_0LE0RD_0RA1LB_0LA1RG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0RF_1LD1RG_0RE0LD_0LA1RB_0RA1LG_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13452_09 : ~halts (TM_from_str "1RB0LC_1LA0LG_0LD0RE_0RE0LB_1RF0LA_1LD0RE_---1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0RG_0RD0LE_0LE0RB_1LF0RA_1RD0LE_---1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F B C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13452_10 : ~halts (TM_from_str "1RB0LC_1LA0LG_0LD1LC_1RD1RE_1RA0RF_1RE1RG_---0LE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13452_11 : ~halts (TM_from_str "1RB0LC_1LA0LG_1LD0RD_0LE1RF_1RF1LC_0RC0LB_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0RG_1RD0LD_0RE1LF_1LF1RC_0LC0RB_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat D C G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13452_12 : ~halts (TM_from_str "1RB0LC_1LA0LG_1RD1LC_1RE1LA_1RA1RF_0RE0RB_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C F E [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=010110 d1=010010 d1a=- *)
Lemma sbc7_13452_13 : ~halts (TM_from_str "1RB0LC_1LA0RA_0RD0LD_0RE---_1RA0LF_1LG1RG_1LE0RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G E A [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1;1;0;1;1] (@nil Sym) [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13452_14 : ~halts (TM_from_str "1RB0LC_1LA0RC_0LD0RE_0RE0LG_1RF0LA_1LD0RE_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LC_0RD0LE_0LE0RG_1LF0RA_1RD0LE_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F G C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
