(* SBC7_13449.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13449) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13449_00 : ~halts (TM_from_str "1RB0LC_1LA0LA_0LD1LC_1RD1RE_1RA0RF_1RE0RG_---1RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13449_01 : ~halts (TM_from_str "1RB0LC_1LA0LA_0LD1LE_1RE1LF_0RF---_1LG0RC_0LD1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0RA_0RD1RE_1LE1RF_0LF---_1RG0LC_0RD1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_13449_02 : ~halts (TM_from_str "1RB0LC_1LA0LC_1RD1LC_1RE1LB_1RA1RF_0RE0RG_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C G F [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_13449_03 : ~halts (TM_from_str "1RB0LC_1LA0LD_0LB0RF_0RE1RD_1RF---_0RG0RA_0RA0LE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C B G [0] [1] [1;0;0] [1] [0;0;1;1;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=010011 d1=001011 d1a=001 *)
Lemma sbc7_13449_04 : ~halts (TM_from_str "1RB0LC_1LA0LD_0LD1RA_1LB1LE_1RF0RG_0LC0RE_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0RD_0RD1LA_1RB1RE_1LF0LG_0RC0LE_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F B D [1] [1] [0;1;0] [1] [0;1;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=010011 d1=001011 d1a=001 *)
Lemma sbc7_13449_05 : ~halts (TM_from_str "1RB0LC_1LA0LD_0LD1RA_1LB1LE_1RF0RG_1LC0RE_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0RD_0RD1LA_1RB1RE_1LF0LG_1RC0LE_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F B D [1] [1] [0;1;0] [1] [0;1;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=010011 d1=001011 d1a=001 *)
Lemma sbc7_13449_06 : ~halts (TM_from_str "1RB0LC_1LA0LD_0LD1RA_1LB1LE_1RF0RG_1RB0RE_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0RD_0RD1LA_1RB1RE_1LF0LG_1LB0LE_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F B D [1] [1] [0;1;0] [1] [0;1;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=010011 d1=001011 d1a=001 *)
Lemma sbc7_13449_07 : ~halts (TM_from_str "1RB0LC_1LA0LD_0LD1RA_1LB1LE_1RF0RG_1RB0RE_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0RD_0RD1LA_1RB1RE_1LF0LG_1LB0LE_---0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F B D [1] [1] [0;1;0] [1] [0;1;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=010011 d1=001011 d1a=001 *)
Lemma sbc7_13449_08 : ~halts (TM_from_str "1RB0LC_1LA0LD_0LD1RF_1LB1LE_1RF0RG_1RB0RE_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0RD_0RD1LF_1RB1RE_1LF0LG_1LB0LE_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F B D [1] [1] [0;1;0] [1] [0;1;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=010011 d1=001011 d1a=001 *)
Lemma sbc7_13449_09 : ~halts (TM_from_str "1RB0LC_1LA0LD_0LD1RF_1LB1LE_1RF0RG_1RB0RE_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0RD_0RD1LF_1RB1RE_1LF0LG_1LB0LE_---0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F B D [1] [1] [0;1;0] [1] [0;1;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13449_10 : ~halts (TM_from_str "1RB0LC_1LA0LD_1LB0LG_0LA1RE_0RF---_1RB0LG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0RD_1RB0RG_0RA1LE_0LF---_1LB0RG_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F B A [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13449_11 : ~halts (TM_from_str "1RB0LC_1LA0LD_1LB0LG_0LA1RE_0RF1RB_1LG0LG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0RD_1RB0RG_0RA1LE_0LF1LB_1RG0RG_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13449_12 : ~halts (TM_from_str "1RB0LC_1LA0LD_1LB0RF_0LA0RE_1LF0RG_1RE---_1RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0RD_1RB0LF_0RA0LE_1RF0LG_1LE---_1LB0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=011010 d1=010010 d1a=- *)
Lemma sbc7_13449_13 : ~halts (TM_from_str "1RB0LC_1LA0LD_1LB0RG_0RA0LE_0RF---_1RG0LF_0RD0LF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B A G [1] [0] [0;1;1] [0] [0;1;1;0;1;0] [0;1;0;0;1;0] [0;1;1;0;1;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=011010 d1=010010 d1a=- *)
Lemma sbc7_13449_14 : ~halts (TM_from_str "1RB0LC_1LA0LD_1LB0RG_0RA0LE_0RF0LF_1RG---_0RD0LE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B A G [1] [0] [0;1;1] [0] [0;1;1;0;1;0] [0;1;0;0;1;0] [0;1;1;0;1;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.
