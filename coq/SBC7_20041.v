(* SBC7_20041.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20041) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=111010 d1=110010 d1a=- *)
Lemma sbc7_20041_00 : ~halts (TM_from_str "1RB1RB_0RC1RB_1RD1RE_0LE0RG_1LF0RD_0LB0LD_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E C A [0] [0] [0;1;0] [0] [1;1;1;0;1;0] [1;1;0;0;1;0] [0;1;0;0;1;0] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20041_01 : ~halts (TM_from_str "1RB1RB_0RC1RD_1LD0RD_0LE1LF_1RB1LC_0RA0LG_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC1LD_1RD0LD_0RE1RF_1LB1RC_0LA0RG_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20041_02 : ~halts (TM_from_str "1RB1RB_0RC1RD_1LD1RF_0LE0RG_1RB0LB_0RD1RA_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B F G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_20041_03 : ~halts (TM_from_str "1RB1RB_0RC1RE_1LD0RA_1LA0LD_0LF1LD_0RA1LG_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC1LE_1RD0LA_1RA0RD_0RF1RD_0LA1RG_---0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D D [1] [0] [0;0;1] [0] [0;0;1;0;1;0] [0;1;1;0;1;0] [0;0;1;0;0;1] [0;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_20041_04 : ~halts (TM_from_str "1RB1RB_0RC1RF_0LD0LG_1LE0LB_1RB1LC_1LF0RA_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC1LF_0RD0RG_1RE0RB_1LB1RC_1RF0LA_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B B C [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=010100 d1=010010 d1a=- *)
Lemma sbc7_20041_05 : ~halts (TM_from_str "1RB1RB_0RC1RF_0LD0RA_1LE---_0LG0LF_0RC0LF_1LA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC1LF_0RD0LA_1RE---_0RG0RF_0LC0RF_1RA0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B C F [1] [0] [0;0;1] [0] [0;1;0;1;0;0] [0;1;0;0;1;0] [0;0;1;0;0;1] (@nil Sym) [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_20041_06 : ~halts (TM_from_str "1RB1RB_0RC1RF_1LD0LC_1LE1LD_1RA0RC_0RA0RG_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G F [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=011110 d1=011011 d1a=- *)
Lemma sbc7_20041_07 : ~halts (TM_from_str "1RB1RB_0RC1RF_1LD0RA_1LE---_0LG0LF_0RC0LB_1LA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC1LF_1RD0LA_1RE---_0RG0RF_0LC0RB_1RA0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B C F [1] [0] [0;0;1] [0] [0;1;1;1;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=011100 d1=010010 d1a=- *)
Lemma sbc7_20041_08 : ~halts (TM_from_str "1RB1RB_0RC1RG_0LD0RA_1LE0RF_0LF1LD_1LA0LC_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC1LG_0RD0LA_1RE0LF_0RF1RD_1RA0RC_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B C D [1] [0] [0;0;1] [0] [0;1;1;1;0;0] [0;1;0;0;1;0] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20041_09 : ~halts (TM_from_str "1RB1RB_0RC1RG_1LD1RF_0LE0RB_1RB0LB_0RD1RA_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B F B [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20041_10 : ~halts (TM_from_str "1RB1RB_1LA0RC_0RD0RG_1LE1RF_0LF0RB_1RC0LC_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_20041_11 : ~halts (TM_from_str "1RB1RB_1LA0RC_1LD1RF_1LE---_1LB0LD_0LG1LF_0LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RA0LC_1RD1LF_1RE---_1RB0RD_0RG1RF_0RD0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D G [1] [0] [0;0;1] [0] [1;0;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_20041_12 : ~halts (TM_from_str "1RB1RB_1LA0RC_1RD1LF_1LE1RB_1LC0LE_0LB0LG_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RA0LC_1LD1RF_1RE1LB_1RC0RE_0RB0RG_1RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C C E [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=111110 d1a=11 *)
Lemma sbc7_20041_13 : ~halts (TM_from_str "1RB1RB_1LB1LC_0LD1RG_1LE0LC_1LF0LA_0RA0RC_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RB1RC_0RD1LG_1RE0RC_1RF0RA_0LA0LC_---0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A D C [0] [0] [0;1;0] [0] [0;0;1;1;1;0] [1;1;1;1;1;0] [0;1;0;0;1;0] [1;1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=011101 d1=111101 d1a=1 *)
Lemma sbc7_20041_14 : ~halts (TM_from_str "1RB1RB_1LB1LC_0LD1RG_1LE1LC_1LF0LA_0RA0RC_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RB1RC_0RD1LG_1RE1RC_1RF0RA_0LA0LC_---0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B C A [1] [1] [0;0;1] [1] [0;1;1;1;0;1] [1;1;1;1;0;1] [0;0;1;0;0;1] [1] [0;1;0;1] 15000%N. Qed.
