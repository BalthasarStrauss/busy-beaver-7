(* SBC7_17160.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17160) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_17160_00 : ~halts (TM_from_str "1RB1RF_0RC0LG_0LD---_1LE0RE_1RA0LB_1RD0RF_1LA1RG") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B A D [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_17160_01 : ~halts (TM_from_str "1RB1RF_0RC0LG_0LD0RB_1RE0LA_0RF0LE_1LC1RA_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B A [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17160_02 : ~halts (TM_from_str "1RB1RF_0RC0LG_0LD1RA_1RE0LD_1LE0LA_0LD---_0RB0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_17160_03 : ~halts (TM_from_str "1RB1RF_0RC0LG_1LD0RA_0LE---_1LB1LE_0LB0RB_1LD1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [1;1;0;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17160_04 : ~halts (TM_from_str "1RB1RF_0RC0LG_1LD1RA_0LE---_1RB0LF_0RC1RD_0RF0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17160_05 : ~halts (TM_from_str "1RB1RF_0RC0LG_1LD1RA_0LE---_1RF0LF_0RC1RD_0RB0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_17160_06 : ~halts (TM_from_str "1RB1RF_0RC0RA_0LD0LG_1LE0LB_1RB1LC_0LF0RC_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC0LA_0RD0RG_1RE0RB_1LB1RC_0RF0LC_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B B C [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_17160_07 : ~halts (TM_from_str "1RB1RF_0RC0RA_0LD0LG_1LE0LB_1RB1LC_0LF1LE_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC0LA_0RD0RG_1RE0RB_1LB1RC_0RF1RE_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B B C [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_17160_08 : ~halts (TM_from_str "1RB1RF_0RC0RA_0LD0LG_1LE0LB_1RB1LC_1LF0RD_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC0LA_0RD0RG_1RE0RB_1LB1RC_1RF0LD_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B B C [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_17160_09 : ~halts (TM_from_str "1RB1RF_0RC0RA_0LD0LG_1LE0LB_1RB1LC_1LG---_1LD0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC0LA_0RD0RG_1RE0RB_1LB1RC_1RG---_1RD0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B B C [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17160_10 : ~halts (TM_from_str "1RB1RF_0RC0RA_0LD1RG_1RC0LE_1LD1RF_1LD0LB_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_17160_11 : ~halts (TM_from_str "1RB1RF_0RC0RA_0RD---_1LE0RG_1LA---_0RD0LF_0RA0LC") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat A D A [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17160_12 : ~halts (TM_from_str "1RB1RF_0RC0RA_0RD---_1LE0RG_1LA---_0RD0LF_0RA0LF") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat F F G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17160_13 : ~halts (TM_from_str "1RB1RF_0RC0RA_0RD0LF_1LE0RG_1LA---_0RD0LC_0RA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat F F G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_17160_14 : ~halts (TM_from_str "1RB1RF_0RC0RA_0RD0LG_1LD1RE_1LG1LA_---1LC_1RB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC0LA_0LD0RG_1RD1LE_1RG1RA_---1RC_1LB0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C G A [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.
