(* SBC7_19604.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19604) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_19604_00 : ~halts (TM_from_str "1RB1LD_1LC1RF_---1RA_0RG0LE_0LF1LB_1RG0LA_0RA0RG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F A G [0] [0] [0;1;0] [0] [0;0;1;1;1;0] [1;0;1;1;1;0] [0;1;0;0;1;0] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011001 d1=011010 d1a=- *)
Lemma sbc7_19604_01 : ~halts (TM_from_str "1RB1LD_1LC1RF_0LA0LD_1RE0RA_0RB0LE_0RD0RG_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A G [0] [0] [0;0;1] [0] [0;1;1;0;0;1] [0;1;1;0;1;0] [0;0;1;0;0;1] (@nil Sym) [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011001 d1=011010 d1a=- *)
Lemma sbc7_19604_02 : ~halts (TM_from_str "1RB1LD_1LC1RF_0LA0LD_1RE0RA_0RB0LE_0RD1RG_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A G [0] [0] [0;0;1] [0] [0;1;1;0;0;1] [0;1;1;0;1;0] [0;0;1;0;0;1] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=011 *)
Lemma sbc7_19604_03 : ~halts (TM_from_str "1RB1LD_1LC1RF_0LD0LD_1LE0RB_1RA1LG_1LB0RE_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC1LF_0RD0RD_1RE0LB_1LA1RG_1RB0LE_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E E D [0] [1] [1;0;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;0;0;1;0;0] [0;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19604_04 : ~halts (TM_from_str "1RB1LD_1LC1RF_0LF0RA_0RD0RE_0RB0RG_1RE0LE_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19604_05 : ~halts (TM_from_str "1RB1LD_1LC1RF_0LF0RA_0RE---_0RB0RD_1RG0LG_0RB0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_19604_06 : ~halts (TM_from_str "1RB1LD_1LC1RF_0LF0RA_1LE1RE_0LB0RG_1RA---_0RD0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A D [1] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19604_07 : ~halts (TM_from_str "1RB1LD_1LC1RF_0LF1RA_0RB0LE_0RB0RG_1RD0LD_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19604_08 : ~halts (TM_from_str "1RB1LD_1LC1RF_0RA0RD_0LF0RE_0RB---_1RG0LG_0RB1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_19604_09 : ~halts (TM_from_str "1RB1LD_1LC1RF_0RG0RA_0LE---_0RA0LG_1RC1RD_1LE0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A F [1] [0] [0;1] [0] [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_19604_10 : ~halts (TM_from_str "1RB1LD_1LC1RF_0RG1RA_---0LE_0LF0LA_1RC0LA_1RB0RC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F G C [0] [0] [0;1;0] [0] [0;0;1;1;1;0] [1;0;1;1;1;0] [0;1;0;0;1;0] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_19604_11 : ~halts (TM_from_str "1RB1LD_1LC1RF_0RG1RA_---0LE_0LF1LB_1RC0LA_1RB0RC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F G C [0] [0] [0;1;0] [0] [0;0;1;1;1;0] [1;0;1;1;1;0] [0;1;0;0;1;0] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_19604_12 : ~halts (TM_from_str "1RB1LD_1LC1RF_0RG1RA_---0LE_0LF1RE_1RC0LA_1RB0RC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F G C [0] [0] [0;1;0] [0] [0;0;1;1;1;0] [1;0;1;1;1;0] [0;1;0;0;1;0] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19604_13 : ~halts (TM_from_str "1RB1LD_1LC1RF_1LA0LD_1RE0RC_0LA0RB_---0RG_1RD0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [1] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19604_14 : ~halts (TM_from_str "1RB1LD_1LC1RF_1LA1RC_0RE0LA_1RB0LF_0LG---_1LE0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC1LF_1RA1LC_0LE0RA_1LB0RF_0RG---_1RE0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.
