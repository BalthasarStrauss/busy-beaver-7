(* SBC7_14527.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14527) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=110 d1=010 d1a=- *)
Lemma sbc7_14527_00 : ~halts (TM_from_str "1RB0RA_1RC1RD_1LB0RA_0RA0LE_1LG1RF_0RE---_0LD0RC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G A D [1] [0] [0] [0] [1;1;0] [0;1;0] [0;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=101110 d1=001110 d1a=- *)
Lemma sbc7_14527_01 : ~halts (TM_from_str "1RB0RA_1RC1RD_1LD---_0LE0RD_1LF0LE_1LG0LE_1RA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1LC1LD_1RD---_0RE0LD_1RF0RE_1RG0RE_1LA1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B E D [1] [0] [0;0;1] [0] [1;0;1;1;1;0] [0;0;1;1;1;0] [0;0;1;0;0;1] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=101110 d1=001110 d1a=- *)
Lemma sbc7_14527_02 : ~halts (TM_from_str "1RB0RA_1RC1RD_1LD---_0LE0RD_1LF0LE_1LG0RG_1RA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1LC1LD_1RD---_0RE0LD_1RF0RE_1RG0LG_1LA1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B E D [1] [0] [0;0;1] [0] [1;0;1;1;1;0] [0;0;1;1;1;0] [0;0;1;0;0;1] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_14527_03 : ~halts (TM_from_str "1RB0RA_1RC1RD_1LD---_0RF0RE_1RA1LF_1RE0LG_1LE1RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat G B A [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_14527_04 : ~halts (TM_from_str "1RB0RA_1RC1RD_1LD1LA_0LG0LE_1RB0LF_1LD---_1LB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1LC1LD_1RD1RA_0RG0RE_1LB0RF_1RD---_1RB1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B F D [1] [0] [0;0;1] [0] [0;0;1;0;1;0] [0;1;1;0;1;0] [0;0;1;0;0;1] [0;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_14527_05 : ~halts (TM_from_str "1RB0RA_1RC1RD_1LD1LG_0LF0LE_1RB0LC_1LB1LD_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1LC1LD_1RD1RG_0RF0RE_1LB0RC_1RB1RD_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B C D [1] [0] [0;0;1] [0] [0;0;1;0;1;0] [0;1;1;0;1;0] [0;0;1;0;0;1] [0;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=111010 d1=110110 d1a=11 *)
Lemma sbc7_14527_06 : ~halts (TM_from_str "1RB0RA_1RC1RE_1LD0LA_1LA0LE_1LF0RE_0LC0LG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1LC1LE_1RD0RA_1RA0RE_1RF0LE_0RC0RG_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B C F [1] [0] [0;1;0] [0] [1;1;1;0;1;0] [1;1;0;1;1;0] [0;1;0;0;1;0] [1;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=111010 d1=110110 d1a=11 *)
Lemma sbc7_14527_07 : ~halts (TM_from_str "1RB0RA_1RC1RE_1LD0LA_1LA0LE_1LF0RE_0LC1LG_---1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1LC1LE_1RD0RA_1RA0RE_1RF0LE_0RC1RG_---1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B C F [1] [0] [0;1;0] [0] [1;1;1;0;1;0] [1;1;0;1;1;0] [0;1;0;0;1;0] [1;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001011 d1=011011 d1a=011 *)
Lemma sbc7_14527_08 : ~halts (TM_from_str "1RB0RA_1RC1RE_1LD0LC_1LE1LC_1RF0RG_---1RA_1RA1LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C B A [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_14527_09 : ~halts (TM_from_str "1RB0RA_1RC1RE_1LD0LG_1RF1LE_0LC0RD_0RE0RA_---1LF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D A D [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_14527_10 : ~halts (TM_from_str "1RB0RA_1RC1RE_1LD0RG_1RA1LE_0LF0RD_1LD0LF_---1LA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F B A [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_14527_11 : ~halts (TM_from_str "1RB0RA_1RC1RE_1LD1RG_1RA1LE_0LF0RD_1LD0LF_---1RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F B A [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=110 d1=010 d1a=- *)
Lemma sbc7_14527_12 : ~halts (TM_from_str "1RB0RA_1RC1RE_1RD0LB_0LE0LB_0RA0LF_1LD1RG_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D A E [1] [0] [0] [0] [1;1;0] [0;1;0] [0;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=110 d1=010 d1a=- *)
Lemma sbc7_14527_13 : ~halts (TM_from_str "1RB0RA_1RC1RE_1RD0LB_0LE0RA_0RA0LF_1LD1RG_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D A E [1] [0] [0] [0] [1;1;0] [0;1;0] [0;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=110 d1=010 d1a=- *)
Lemma sbc7_14527_14 : ~halts (TM_from_str "1RB0RA_1RC1RE_1RD0RA_0LE0LB_0RA0LF_1LD1RG_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D A E [1] [0] [0] [0] [1;1;0] [0;1;0] [0;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.
