(* SBC7_13324.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13324) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_13324_00 : ~halts (TM_from_str "1RB0LB_1LC0RF_0LE0RD_1RA1RC_1LF0LE_1RG1LC_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LF_0RE0LD_1LA1LC_1RF0RE_1LG1RC_---1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E F [1] [0] [1;0] [0] [1;1;0;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_13324_01 : ~halts (TM_from_str "1RB0LB_1LC0RF_0LF0LD_1LE---_1LA0LB_1LE1RG_1LB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LF_0RF0RD_1RE---_1RA0RB_1RE1LG_1RB0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A C E [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13324_02 : ~halts (TM_from_str "1RB0LB_1LC0RF_0RB1LD_1LE0LG_1RF0LD_1RB1LA_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LF_0LB1RD_1RE0RG_1LF0RD_1LB1RA_---1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_13324_03 : ~halts (TM_from_str "1RB0LB_1LC0RF_0RC0LD_1LE0RG_1RE1RF_1RA0RG_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_13324_04 : ~halts (TM_from_str "1RB0LB_1LC0RF_0RC0LD_1LE1LC_1RE1RF_1RA1RG_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=0111 d1a=011 *)
Lemma sbc7_13324_05 : ~halts (TM_from_str "1RB0LB_1LC0RF_0RC1LD_1LE0RA_1RE1RD_1RA0RG_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [1] [1] [1;0] [1] [1;0;0;1] [0;1;1;1] [1;0;1;0] [0;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=0111 d1a=011 *)
Lemma sbc7_13324_06 : ~halts (TM_from_str "1RB0LB_1LC0RF_0RC1LD_1LE0RA_1RE1RD_1RA0RG_1LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [1] [1] [1;0] [1] [1;0;0;1] [0;1;1;1] [1;0;1;0] [0;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=0111 d1a=011 *)
Lemma sbc7_13324_07 : ~halts (TM_from_str "1RB0LB_1LC0RF_0RC1LD_1LE0RA_1RE1RD_1RA1RG_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [1] [1] [1;0] [1] [1;0;0;1] [0;1;1;1] [1;0;1;0] [0;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_13324_08 : ~halts (TM_from_str "1RB0LB_1LC0RF_0RE0LD_1LE---_0RA1LF_1RG0RA_0LF1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F G [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_13324_09 : ~halts (TM_from_str "1RB0LB_1LC0RF_0RE0LD_1LE---_1RE1LF_1RG0RA_0LF1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F G [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_13324_10 : ~halts (TM_from_str "1RB0LB_1LC0RF_0RF1LD_1LE1RF_0LB0LG_1RA0LC_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LF_0LF1RD_1RE1LF_0RB0RG_1LA0RC_---0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D G [1] [1] [1;0;1] [1] [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_13324_11 : ~halts (TM_from_str "1RB0LB_1LC0RF_0RG0LD_1LE---_1RB0LC_0RA0LC_1LB1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LF_0LG0RD_1RE---_1LB0RC_0LA0RC_1RB1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [1] [1;0] [1] [1;1;0;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_13324_12 : ~halts (TM_from_str "1RB0LB_1LC0RF_0RG0LD_1LE---_1RB1LG_0RA0LC_1LC1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LF_0LG0RD_1RE---_1LB1RG_0LA0RC_1RC1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [1] [1;0] [1] [1;1;0;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13324_13 : ~halts (TM_from_str "1RB0LB_1LC0RF_1LA0LD_0LE---_0LB0LB_0RG1RE_1LE1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LF_1RA0RD_0RE---_0RB0RB_0LG1LE_1RE1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G B D [0] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13324_14 : ~halts (TM_from_str "1RB0LB_1LC0RF_1LA0LD_0LE---_1RD0LB_1RG0RF_1LE0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LF_1RA0RD_0RE---_1LD0RB_1LG0LF_1RE0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G B D [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
