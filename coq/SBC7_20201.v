(* SBC7_20201.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20201) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_20201_00 : ~halts (TM_from_str "1RB1RE_0LC0LF_0RD1LD_1LE0LG_0RA1RF_0LC1LB_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC0RF_0LD1RD_1RE0RG_0LA1LF_0RC1RB_1LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A C E [0] [0] [1;0] [0] [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_20201_01 : ~halts (TM_from_str "1RB1RE_0LC0LF_0RG1LD_1LE0LG_0RA1RF_0LC1LB_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC0RF_0LG1RD_1RE0RG_0LA1LF_0RC1RB_1LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A C E [0] [0] [1;0] [0] [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_20201_02 : ~halts (TM_from_str "1RB1RE_0LC0LF_1LD1LC_1RE1LB_1LC0RA_1LG0RD_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC0RF_1RD1RC_1LE1RB_1RC0LA_1RG0LD_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_20201_03 : ~halts (TM_from_str "1RB1RE_0LC0LF_1RA0LD_1LC1RD_1RF---_0RA0RG_1RF0LF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D G F [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_20201_04 : ~halts (TM_from_str "1RB1RE_0LC0LF_1RA0LD_1LC1RD_1RF---_0RA0RG_1RF1RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D G F [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20201_05 : ~halts (TM_from_str "1RB1RE_0LC0LF_1RA0LD_1LC1RD_1RF---_0RC0RG_1RF1RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F B [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20201_06 : ~halts (TM_from_str "1RB1RE_0LC0LF_1RA0LD_1LC1RD_1RF0LG_0RA0RE_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F B [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20201_07 : ~halts (TM_from_str "1RB1RE_0LC0LF_1RA0LD_1LC1RD_1RF0LG_0RC0RE_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F B [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20201_08 : ~halts (TM_from_str "1RB1RE_0LC0LF_1RA0LD_1LC1RD_1RF0RG_0RC0RE_---1LA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20201_09 : ~halts (TM_from_str "1RB1RE_0LC0LF_1RA0LD_1LC1RD_1RF1LG_0RA0RE_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F B [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_20201_10 : ~halts (TM_from_str "1RB1RE_0LC0LF_1RE1LD_1LB0RA_0RA1LD_0LC0LG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC0RF_1LE1RD_1RB0LA_0LA1RD_0RC0RG_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_20201_11 : ~halts (TM_from_str "1RB1RE_0LC0LF_1RE1LD_1LB0RA_0RA1LD_0LC1LG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC0RF_1LE1RD_1RB0LA_0LA1RD_0RC1RG_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_20201_12 : ~halts (TM_from_str "1RB1RE_0LC0LG_0RE0LD_1LC1RD_1RG1LF_1RA---_0RA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B G [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_20201_13 : ~halts (TM_from_str "1RB1RE_0LC0LG_1LF0LD_0RE---_1LC0RA_1RE1LB_0RA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC0RG_1RF0RD_0LE---_1RC0LA_1LE1RB_0LA0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [1;0] [0] [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_20201_14 : ~halts (TM_from_str "1RB1RE_0LC0LG_1LF1LD_0RA0RD_0RB0RF_1RD1LB_1LF---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F D F [1] [0] [0;1;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.
